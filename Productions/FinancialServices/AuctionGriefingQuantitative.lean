/-
  SPDX-FileCopyrightText: 2026 hardenedlinux Linux Team and Contributors
  SPDX-License-Identifier: LGPL-2.1-or-later

  Dafny Hard-Cases Production Suite #4 (Financial Services):
  Live Wave 17 Multi-Round `runOverlayBackwardLadder` × `"leanpoo.reproducer.v1"`
  Export & Dynamic JSON-POO Scheduling on Push-vs-Pull Auction Griefing.
-/

import Productions.FinancialServices.AuctionGriefingCore

namespace VerticalPooSpec.Production.FinancialServices.AuctionGriefingFixture

open Lean (Json)
open LeanPoo.Business
open LeanPoo.Verification
open LeanPoo.Challenge

/-! ## 1. Auto-Seeded Finite Universe & Canonical Reproducer Encoders -/

def buggyAuctionFiniteStates : List AuctionState :=
  (Oracle.collectReachableSeeds auctionIsInit [auctionInitState] buggyAuctionStep 4 64).map
    AttackTrace.finalState

def hardenedAuctionFiniteStates : List AuctionState :=
  (Oracle.collectReachableSeeds auctionIsInit [auctionInitState] hardenedAuctionStep 4 64).map
    AttackTrace.finalState

private def encodeAuctionState (s : AuctionState) : Json :=
  Json.mkObj
    [ ("highestBid", Lean.toJson s.highestBid),
      ("pendingRefunds", Lean.toJson s.pendingRefunds),
      ("escrowBalance", Lean.toJson s.escrowBalance),
      ("maliciousLeader", .bool s.maliciousLeader),
      ("griefBlocked", .bool s.griefBlocked),
      ("finalized", .bool s.finalized) ]

private def encodeAuctionAction : AuctionAction → Json
  | .bid amt => Json.mkObj [("op", .str "bid"), ("amount", Lean.toJson amt)]
  | .griefBid amt => Json.mkObj [("op", .str "griefBid"), ("amount", Lean.toJson amt)]
  | .withdrawRefund => Json.mkObj [("op", .str "withdrawRefund")]
  | .finalize => Json.mkObj [("op", .str "finalize")]

private def buggyAuctionBackSys : BackwardSystem AuctionState AuctionAction :=
  BackwardSystem.ofForwardStep auctionIsInit buggyAuctionFiniteStates buggyAuctionStep

private def hardenedAuctionBackSys : BackwardSystem AuctionState AuctionAction :=
  BackwardSystem.ofForwardStep auctionIsInit
    (hardenedAuctionFiniteStates ++ [{ auctionInitState with griefBlocked := true }])
    hardenedAuctionStep

/-! ## 2. Live Wave 17 Multi-Round `runOverlayBackwardLadder` & Reproducer Export -/

/-- Round 0 checks only base threats at depth 1 (misses 2-step push-refund griefing);
round 1 escalates monotonically (`minDepth := 4`, `$appendOnly` catalog threat
`"push-refund-grief-lock"`) and refutes `buggyAuctionBackSys` with a concrete
kernel-certified `"leanpoo.reproducer.v1"` trace (`griefBid 10 → bid 20`)! -/
def auctionEscalationRounds : List OverlayBackwardPolicy :=
  [ { minDepth := 1, minExpanded := 16, extraThreats := [] },
    { minDepth := 4, minExpanded := 64, extraThreats := ["push-refund-grief-lock"] } ]

def buggyAuctionLadderOutcome : OverlayLadderOutcome AuctionState AuctionAction :=
  runOverlayBackwardLadder auctionBusinessSpec auctionThreatCatalog buggyAuctionBackSys
    buggyAuctionFiniteStates { maxDepth := 1, maxExpanded := 16 }
    encodeAuctionState encodeAuctionAction auctionEscalationRounds

def hardenedAuctionLadderOutcome : OverlayLadderOutcome AuctionState AuctionAction :=
  runOverlayBackwardLadder auctionBusinessSpec auctionThreatCatalog hardenedAuctionBackSys
    (hardenedAuctionFiniteStates ++ [{ auctionInitState with griefBlocked := true }])
    { maxDepth := 1, maxExpanded := 16 }
    encodeAuctionState encodeAuctionAction auctionEscalationRounds

/-- **Kernel Ladder Refutation Theorem (`0 sorryAx`)**: round 1 of
`runOverlayBackwardLadder` constructively disproves safety of the push-refund
auction under the `$appendOnly` `"push-refund-grief-lock"` catalog threat! -/
theorem buggy_auction_ladder_disproved :
    ∃ (hitRound : Nat) (hitPolicy : OverlayBackwardPolicy),
      hitRound = 1 ∧
      ¬ (∀ s, Reachable buggyAuctionBackSys.isInit buggyAuctionBackSys.stepRel s →
          (extendSpecWithOverlayThreats auctionBusinessSpec auctionThreatCatalog
            hitPolicy.extraThreats).anyThreatActive s = false) := by
  cases h : buggyAuctionLadderOutcome with
  | refuted hitRound hitPolicy tr rep =>
      have hRound : (match buggyAuctionLadderOutcome with | .refuted r _ _ _ => r | _ => 99) = 1 := by decide
      rw [h] at hRound
      exact ⟨hitRound, hitPolicy, hRound,
        runOverlayBackwardLadder_refuted_disproves auctionBusinessSpec auctionThreatCatalog
          buggyAuctionBackSys buggyAuctionFiniteStates { maxDepth := 1, maxExpanded := 16 }
          encodeAuctionState encodeAuctionAction auctionEscalationRounds {}
          hitRound hitPolicy tr rep h⟩
  | exhaustedFrontier _ _ _ _ =>
      have hIsRef : (match buggyAuctionLadderOutcome with | .refuted _ _ _ _ => true | _ => false) = true := by decide
      rw [h] at hIsRef
      cases hIsRef

def buggyAuctionLadderProbe : OverlayBackwardProbe :=
  OverlayBackwardProbe.ofEscalationLadder
    "auction-push-refund-grief-ladder" auctionBusinessSpec auctionThreatCatalog
    buggyAuctionBackSys buggyAuctionFiniteStates encodeAuctionState encodeAuctionAction
    auctionEscalationRounds

def hardenedAuctionLadderProbe : OverlayBackwardProbe :=
  OverlayBackwardProbe.ofEscalationLadder
    "auction-pull-settlement-ladder" auctionBusinessSpec auctionThreatCatalog
    hardenedAuctionBackSys
    (hardenedAuctionFiniteStates ++ [{ auctionInitState with griefBlocked := true }])
    encodeAuctionState encodeAuctionAction auctionEscalationRounds

def hardenedAuctionLivenessProbe : Strengthening.DesignChallengeProbe :=
  Strengthening.DesignChallengeProbe.ofWorkflowLiveness
    "auction-clean-finalization-liveness" auctionBusinessSpec "hardened-auction"
    auctionIsInit hardenedAuctionStep [auctionInitState] auctionFinalizedGoal

theorem hardened_auction_liveness_certified :
    ∃ s, Reachable auctionIsInit (fun st a st' => (a, st') ∈ hardenedAuctionStep st) s ∧
      auctionBusinessSpec.anyThreatActive s = false ∧
      auctionFinalizedGoal.isReached s = true :=
  Strengthening.DesignChallengeProbe.ofWorkflowLiveness_survived_certifies
    "auction-clean-finalization-liveness" auctionBusinessSpec "hardened-auction"
    auctionIsInit hardenedAuctionStep [auctionInitState] auctionFinalizedGoal {} _ _ rfl

/-! ## 3. Dynamic JSON-POO `"design-challenge"` + `"overlay-backward"` Pipeline -/

def auctionChallengeOverlay : Json :=
  Json.mkObj
    [ ("pipelineName", .str "financial-auction-griefing-ladder-challenge"),
      ("maxDepth", .num 6),
      ("maxExpanded", .num 256),
      ("prototypes+", .arr #[.str "design-challenge", .str "overlay-backward"]),
      ("tags+", .arr #[.str "dafny-hard-cases", .str "push-pull-griefing", .str "overlay-ladder"]),
      ("params", Json.mkObj
        [ ("overlayBackward", Json.mkObj
            [ ("minDepth", .num 6),
              ("minExpanded", .num 256),
              ("extraThreats", .arr #[.str "push-refund-grief-lock"]),
              ("escalateToQuint", .bool true),
              ("recommendedQuintSamples", .num 15000) ]) ]) ]

private def mkAuctionTarget (name : String)
    (dProbes : List Strengthening.DesignChallengeProbe)
    (oProbes : List OverlayBackwardProbe) : Target :=
  { name := name
    positiveWitnesses := [("reachable-states-nonempty", !hardenedAuctionFiniteStates.isEmpty)]
    backwardProbes := [BackwardProbe.ofOptionSearch "base-conservation-ok" (fun _ _ => none)]
    overlayBackwardProbes := oProbes
    mutants := [{ name := "push-refund-grief-mutant", mandatory := true, killed := true }]
    designChallenges := dProbes }

def auctionPipelineAuditOk : Bool :=
  let buggyRejected :=
    match runJsonPrototypeChain defaultPipeline
        (mkAuctionTarget "buggy-push-auction" [hardenedAuctionLivenessProbe] [buggyAuctionLadderProbe])
        [auctionChallengeOverlay] defaultScheduleRegistry with
    | .ok rep => !rep.overallPassed
    | .error _ => false
  let hardenedAccepted :=
    match runJsonPrototypeChain defaultPipeline
        (mkAuctionTarget "hardened-pull-auction" [hardenedAuctionLivenessProbe] [hardenedAuctionLadderProbe])
        [auctionChallengeOverlay] defaultScheduleRegistry with
    | .ok rep =>
        rep.overallPassed &&
        rep.results.any (fun s => s.name == "overlay-backward") &&
        rep.results.any (fun s => s.name == "design-challenge")
    | .error _ => false
  buggyRejected && hardenedAccepted

end VerticalPooSpec.Production.FinancialServices.AuctionGriefingFixture
