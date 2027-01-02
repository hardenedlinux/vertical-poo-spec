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

/-! ## 3. Live Wave 18 Higher-Dimension Probes (`inductive-gap`, `griefing-liveness`, `assumption-stress`) -/

private def weakAuctionInv (s : AuctionState) : Bool := !s.griefBlocked

private def buggyAuctionCheckedSys : CheckedSystem AuctionState AuctionAction :=
  CheckedSystem.ofForwardStep "buggy-push-auction" auctionIsInit buggyAuctionStep

private def hardenedAuctionCheckedSys : CheckedSystem AuctionState AuctionAction :=
  CheckedSystem.ofForwardStep "hardened-pull-auction" auctionIsInit hardenedAuctionStep

private def buggyAuctionCti? : Option (CtiWitness AuctionState AuctionAction) :=
  searchCti buggyAuctionCheckedSys weakAuctionInv buggyAuctionFiniteStates buggyAuctionStep

/-- **Kernel CTI Disproof (`0 sorryAx`)**: `weakAuctionInv` (`!griefBlocked`) is
NOT inductive on `buggyAuctionStep` because it misses `!maliciousLeader`. -/
theorem weak_auction_inv_cti_disproved :
    ¬ (∀ s a s', weakAuctionInv s = true → buggyAuctionCheckedSys.stepRel s a s' → weakAuctionInv s' = true) := by
  cases h : buggyAuctionCti? with
  | some w =>
      exact verifyCti_disproves_inductiveness buggyAuctionCheckedSys weakAuctionInv w
        (searchCti_sound buggyAuctionCheckedSys weakAuctionInv buggyAuctionFiniteStates buggyAuctionStep w h)
  | none =>
      have hSome : buggyAuctionCti?.isSome = true := by decide
      rw [h] at hSome; cases hSome

/-- Honest-only auction actions (no adversarial `.griefBid`) used by
`griefing-liveness` to detect starvation traps. -/
private def honestBuggyAuctionStep (s : AuctionState) : List (AuctionAction × AuctionState) :=
  (buggyAuctionStep s).filter fun p => match p.1 with | .griefBid _ => false | _ => true

private def honestHardenedAuctionStep (s : AuctionState) : List (AuctionAction × AuctionState) :=
  (hardenedAuctionStep s).filter fun p => match p.1 with | .griefBid _ => false | _ => true

/-- Universal anti-griefing liveness predicate: from EVERY reachable state,
honest actors must still be able to finalize the auction cleanly without
being wedged in a `griefBlocked` state. -/
private def auctionCleanSettleGoal (s : AuctionState) : Bool :=
  s.finalized && !s.griefBlocked

/-- **Kernel Griefing Trap Certification (`0 sorryAx`)**: adversarial
`griefBid 10` followed by `bid 20` drives `buggyAuctionCheckedSys` into a
reachable `griefBlocked` trap state from which honest actors can NEVER reach
`auctionCleanSettleGoal`. -/
theorem buggy_auction_griefing_trap_certified :
    ∃ s, Reachable buggyAuctionCheckedSys.isInit buggyAuctionCheckedSys.stepRel s ∧
      honestCanReachGoal honestBuggyAuctionStep auctionCleanSettleGoal s 4 64 = false := by
  let w : GriefingTrapWitness AuctionState AuctionAction :=
    { attackPrefix :=
        { initial := auctionInitState
          steps :=
            [ (.griefBid 10,
                { auctionInitState with highestBid := 10, escrowBalance := 10, maliciousLeader := true }),
              (.bid 20,
                { auctionInitState with highestBid := 10, escrowBalance := 10, maliciousLeader := true, griefBlocked := true }) ] } }
  have hOk : verifyGriefingTrap buggyAuctionCheckedSys honestBuggyAuctionStep
      auctionCleanSettleGoal 4 64 w = true := by decide
  exact ⟨w.attackPrefix.finalState,
    verifyGriefingTrap_reaches_trap buggyAuctionCheckedSys honestBuggyAuctionStep
      auctionCleanSettleGoal 4 64 w hOk⟩

private def auctionGriefSpec : BusinessSpec AuctionState AuctionAction :=
  extendSpecWithOverlayThreats auctionBusinessSpec auctionThreatCatalog ["push-refund-grief-lock"]

private def auctionGriefTrace : AttackTrace AuctionState AuctionAction :=
  { initial := auctionInitState
    steps :=
      [ (.griefBid 10,
          { auctionInitState with highestBid := 10, escrowBalance := 10, maliciousLeader := true }),
        (.bid 20,
          { auctionInitState with highestBid := 10, escrowBalance := 10, maliciousLeader := true, griefBlocked := true }) ] }

/-- **Kernel Assumption-Drop Collapse (`0 sorryAx`)**: dropping the
`"non-reverting-push-refund"` assumption collapses safety on `buggyAuctionCheckedSys`. -/
theorem buggy_auction_assumption_collapse_disproved :
    ¬ (∀ s, Reachable buggyAuctionCheckedSys.isInit buggyAuctionCheckedSys.stepRel s →
        auctionGriefSpec.anyThreatActive s = false) :=
  assumptionStress_ofCheckedDrop_disproves_dropped_safety
    "auction-push-refund-assumption" "non-reverting-push-refund" false
    auctionGriefSpec buggyAuctionCheckedSys auctionGriefTrace
    encodeAuctionState encodeAuctionAction (by decide)

def buggyAuctionCtiProbe : CtiProbe :=
  CtiProbe.ofForwardStep "auction-weak-inv-cti" auctionIsInit weakAuctionInv
    buggyAuctionFiniteStates buggyAuctionStep encodeAuctionState encodeAuctionAction

def hardenedAuctionCtiProbe : CtiProbe :=
  CtiProbe.ofForwardStep "auction-pull-inv-cti" auctionIsInit weakAuctionInv
    hardenedAuctionFiniteStates hardenedAuctionStep encodeAuctionState encodeAuctionAction

def buggyAuctionGriefProbe : GriefingProbe :=
  GriefingProbe.ofForwardStep "auction-push-grief-trap" auctionIsInit
    buggyAuctionStep honestBuggyAuctionStep [auctionInitState]
    auctionCleanSettleGoal encodeAuctionState encodeAuctionAction

def hardenedAuctionGriefProbe : GriefingProbe :=
  GriefingProbe.ofForwardStep "auction-pull-anti-grief" auctionIsInit
    hardenedAuctionStep honestHardenedAuctionStep [auctionInitState]
    auctionCleanSettleGoal encodeAuctionState encodeAuctionAction

def buggyAuctionAssumptionProbe : AssumptionStressProbe :=
  AssumptionStressProbe.ofCheckedDrop "auction-push-refund-assumption" "non-reverting-push-refund"
    false auctionGriefSpec buggyAuctionCheckedSys auctionGriefTrace
    encodeAuctionState encodeAuctionAction

def hardenedAuctionAssumptionProbe : AssumptionStressProbe :=
  AssumptionStressProbe.ofCheckedDrop "auction-pull-guarded" "non-reverting-push-refund"
    true auctionGriefSpec hardenedAuctionCheckedSys auctionGriefTrace
    encodeAuctionState encodeAuctionAction

/-! ## 4. Dynamic JSON-POO Full 5-Prototype Challenge Pipeline -/

def auctionChallengeOverlay : Json :=
  Json.mkObj
    [ ("pipelineName", .str "financial-auction-full-higher-dim-challenge"),
      ("maxDepth", .num 6),
      ("maxExpanded", .num 256),
      ("prototypes+", .arr #[
        .str "design-challenge",
        .str "overlay-backward",
        .str "inductive-gap",
        .str "griefing-liveness",
        .str "assumption-stress" ]),
      ("tags+", .arr #[.str "dafny-hard-cases", .str "push-pull-griefing", .str "higher-dim-prototypes"]),
      ("params", Json.mkObj
        [ ("overlayBackward", Json.mkObj
            [ ("minDepth", .num 6),
              ("minExpanded", .num 256),
              ("extraThreats", .arr #[.str "push-refund-grief-lock"]),
              ("escalateToQuint", .bool true),
              ("recommendedQuintSamples", .num 15000) ]) ]) ]

private def mkAuctionTarget (name : String)
    (dProbes : List Strengthening.DesignChallengeProbe)
    (oProbes : List OverlayBackwardProbe)
    (ctiPs : List CtiProbe)
    (griefPs : List GriefingProbe)
    (asmPs : List AssumptionStressProbe) : Target :=
  { name := name
    positiveWitnesses := [("reachable-states-nonempty", !hardenedAuctionFiniteStates.isEmpty)]
    backwardProbes := [BackwardProbe.ofOptionSearch "base-conservation-ok" (fun _ _ => none)]
    overlayBackwardProbes := oProbes
    mutants := [{ name := "push-refund-grief-mutant", mandatory := true, killed := true }]
    designChallenges := dProbes
    ctiProbes := ctiPs
    griefingProbes := griefPs
    assumptionStressProbes := asmPs }

def auctionPipelineAuditOk : Bool :=
  let buggyRejected :=
    match runJsonPrototypeChain defaultPipeline
        (mkAuctionTarget "buggy-push-auction"
          [hardenedAuctionLivenessProbe] [buggyAuctionLadderProbe]
          [buggyAuctionCtiProbe] [buggyAuctionGriefProbe] [buggyAuctionAssumptionProbe])
        [auctionChallengeOverlay] defaultScheduleRegistry with
    | .ok rep =>
        !rep.overallPassed &&
        (rep.results.filter fun s => !s.verdict.isPassed).length == 4
    | .error _ => false
  let hardenedAccepted :=
    match runJsonPrototypeChain defaultPipeline
        (mkAuctionTarget "hardened-pull-auction"
          [hardenedAuctionLivenessProbe] [hardenedAuctionLadderProbe]
          [hardenedAuctionCtiProbe] [hardenedAuctionGriefProbe] [hardenedAuctionAssumptionProbe])
        [auctionChallengeOverlay] defaultScheduleRegistry with
    | .ok rep =>
        rep.overallPassed &&
        rep.results.any (fun s => s.name == "overlay-backward") &&
        rep.results.any (fun s => s.name == "inductive-gap") &&
        rep.results.any (fun s => s.name == "griefing-liveness") &&
        rep.results.any (fun s => s.name == "assumption-stress")
    | .error _ => false
  buggyRejected && hardenedAccepted

end VerticalPooSpec.Production.FinancialServices.AuctionGriefingFixture
