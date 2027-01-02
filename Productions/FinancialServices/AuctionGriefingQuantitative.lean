/-
  SPDX-FileCopyrightText: 2026 hardenedlinux Linux Team and Contributors
  SPDX-License-Identifier: LGPL-2.1-or-later

  Dafny Hard-Cases Production Suite #4 (Financial Services):
  Multi-Round `runOverlayBackwardLadder` × `"leanpoo.reproducer.v1"`
  Export & Dynamic JSON-POO Scheduling on Push-vs-Pull Auction Griefing.
-/

import LeanPoo.Evolution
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

/-! ## 2. Multi-Round `runOverlayBackwardLadder` & Reproducer Export -/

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

/-! ## 3. Inductive, Liveness & Assumption Refutation Probes (`inductive-gap`, `griefing-liveness`, `assumption-stress`) -/

private def weakAuctionInv (s : AuctionState) : Bool := !s.griefBlocked

private def buggyAuctionCheckedSys : CheckedSystem AuctionState AuctionAction :=
  CheckedSystem.ofForwardStep "buggy-push-auction" auctionIsInit buggyAuctionStep

private def hardenedAuctionCheckedSys : CheckedSystem AuctionState AuctionAction :=
  CheckedSystem.ofForwardStep "hardened-pull-auction" auctionIsInit hardenedAuctionStep

private def buggyAuctionCti? : Option (Inductive.CtiWitness AuctionState AuctionAction) :=
  Inductive.searchCti buggyAuctionCheckedSys weakAuctionInv buggyAuctionFiniteStates buggyAuctionStep

/-- **Kernel CTI Disproof (`0 sorryAx`)**: `weakAuctionInv` (`!griefBlocked`) is
NOT inductive on `buggyAuctionStep` because it misses `!maliciousLeader`. -/
theorem weak_auction_inv_cti_disproved :
    ¬ (∀ s a s', weakAuctionInv s = true → buggyAuctionCheckedSys.stepRel s a s' → weakAuctionInv s' = true) := by
  cases h : buggyAuctionCti? with
  | some w =>
      exact Inductive.verifyCti_disproves_inductiveness buggyAuctionCheckedSys weakAuctionInv w
        (Inductive.searchCti_sound buggyAuctionCheckedSys weakAuctionInv buggyAuctionFiniteStates buggyAuctionStep w h)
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
      Inductive.honestCanReachGoal honestBuggyAuctionStep auctionCleanSettleGoal s 4 64 = false := by
  let w : Inductive.GriefingTrapWitness AuctionState AuctionAction :=
    { attackPrefix :=
        { initial := auctionInitState
          steps :=
            [ (.griefBid 10,
                { auctionInitState with highestBid := 10, escrowBalance := 10, maliciousLeader := true }),
              (.bid 20,
                { auctionInitState with highestBid := 10, escrowBalance := 10, maliciousLeader := true, griefBlocked := true }) ] } }
  have hOk : Inductive.verifyGriefingTrap buggyAuctionCheckedSys honestBuggyAuctionStep
      auctionCleanSettleGoal 4 64 w = true := by decide
  exact ⟨w.attackPrefix.finalState,
    Inductive.verifyGriefingTrap_reaches_trap buggyAuctionCheckedSys honestBuggyAuctionStep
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
  Inductive.assumptionStress_ofCheckedDrop_disproves_dropped_safety
    "auction-push-refund-assumption" "non-reverting-push-refund" false
    auctionGriefSpec buggyAuctionCheckedSys auctionGriefTrace
    encodeAuctionState encodeAuctionAction (by decide)

def buggyAuctionCtiProbe : Inductive.CtiProbe :=
  Inductive.CtiProbe.ofForwardStep "auction-weak-inv-cti" auctionIsInit weakAuctionInv
    buggyAuctionFiniteStates buggyAuctionStep encodeAuctionState encodeAuctionAction

def hardenedAuctionCtiProbe : Inductive.CtiProbe :=
  Inductive.CtiProbe.ofForwardStep "auction-pull-inv-cti" auctionIsInit weakAuctionInv
    hardenedAuctionFiniteStates hardenedAuctionStep encodeAuctionState encodeAuctionAction

def buggyAuctionGriefProbe : Inductive.GriefingProbe :=
  Inductive.GriefingProbe.ofForwardStep "auction-push-grief-trap" auctionIsInit
    buggyAuctionStep honestBuggyAuctionStep [auctionInitState]
    auctionCleanSettleGoal encodeAuctionState encodeAuctionAction

def hardenedAuctionGriefProbe : Inductive.GriefingProbe :=
  Inductive.GriefingProbe.ofForwardStep "auction-pull-anti-grief" auctionIsInit
    hardenedAuctionStep honestHardenedAuctionStep [auctionInitState]
    auctionCleanSettleGoal encodeAuctionState encodeAuctionAction

def buggyAuctionAssumptionProbe : Inductive.AssumptionStressProbe :=
  Inductive.AssumptionStressProbe.ofCheckedDrop "auction-push-refund-assumption" "non-reverting-push-refund"
    false auctionGriefSpec buggyAuctionCheckedSys auctionGriefTrace
    encodeAuctionState encodeAuctionAction

def hardenedAuctionAssumptionProbe : Inductive.AssumptionStressProbe :=
  Inductive.AssumptionStressProbe.ofCheckedDrop "auction-pull-guarded" "non-reverting-push-refund"
    true auctionGriefSpec hardenedAuctionCheckedSys auctionGriefTrace
    encodeAuctionState encodeAuctionAction

/-! ## 3b. Order-Dependence (`interleaving-schedule`) & State-Migration (`state-migration`) Probes -/

private def buggyAuctionOrderStep (s : AuctionState) : List (AuctionAction × AuctionState) :=
  [ (.griefBid 10,
      if s.highestBid < 10 then
        { s with highestBid := 10, escrowBalance := s.escrowBalance + 10, maliciousLeader := true }
      else s),
    (.bid 20,
      if s.maliciousLeader then { s with griefBlocked := true }
      else if s.highestBid < 20 then { s with highestBid := 20, escrowBalance := s.escrowBalance + 20 }
      else s) ]

private def hardenedAuctionOrderStep (s : AuctionState) : List (AuctionAction × AuctionState) :=
  [ (.griefBid 10, { s with highestBid := max s.highestBid 10, escrowBalance := s.escrowBalance + 10 }),
    (.bid 20, { s with highestBid := max s.highestBid 20, escrowBalance := s.escrowBalance + 20 }) ]

private def auctionOrderSafe (s1 s2 : AuctionState) : Bool :=
  (s1.griefBlocked == s2.griefBlocked) && (s1.highestBid == s2.highestBid)

private def buggyAuctionInterleaving? : Option (Relational.InterleavingWitness AuctionState AuctionAction) :=
  Relational.searchInterleavingDivergence buggyAuctionOrderStep auctionOrderSafe
    [auctionInitState] [(.griefBid 10, .bid 20)]

/-- **Kernel Interleaving Disproof (`0 sorryAx`)**: front-running an honest bid
with a griefing bid diverges auction outcome and triggers `griefBlocked = true`. -/
theorem buggy_auction_interleaving_disproved :
    ¬ (∀ s a1 a2 m1 e1 m2 e2,
        (a1, m1) ∈ buggyAuctionOrderStep s → (a2, e1) ∈ buggyAuctionOrderStep m1 →
        (a2, m2) ∈ buggyAuctionOrderStep s → (a1, e2) ∈ buggyAuctionOrderStep m2 →
        auctionOrderSafe e1 e2 = true) := by
  cases h : buggyAuctionInterleaving? with
  | some w =>
      refine Relational.verifyInterleavingDivergence_disproves_commutativity
        (fun s a s' => (a, s') ∈ buggyAuctionOrderStep s)
        (fun s a s' => (buggyAuctionOrderStep s).any fun p => p.1 == a && p.2 == s')
        (fun s a s' hChk => by
          obtain ⟨⟨a0, s0⟩, hMem, hEq⟩ := List.any_eq_true.mp hChk
          simp only [Bool.and_eq_true, beq_iff_eq] at hEq
          rcases hEq with ⟨rfl, rfl⟩; exact hMem)
        auctionOrderSafe w
        (Relational.searchInterleavingDivergence_sound buggyAuctionOrderStep auctionOrderSafe
          [auctionInitState] [(.griefBid 10, .bid 20)] w h)
  | none =>
      have hSome : buggyAuctionInterleaving?.isSome = true := by decide
      rw [h] at hSome; cases hSome

private def auctionEscrowInv (s : AuctionState) : Bool :=
  decide (s.highestBid ≤ s.escrowBalance) && !s.griefBlocked

private def buggyAuctionPushToPullMigrate (s : AuctionState) : AuctionState :=
  { s with escrowBalance := 0 }

private def auctionV1ActiveState : AuctionState :=
  { auctionInitState with highestBid := 20, escrowBalance := 20 }

private def buggyAuctionMigration? : Option (Relational.StateMigrationWitness AuctionState AuctionState) :=
  Relational.searchMigrationBreakage auctionEscrowInv buggyAuctionPushToPullMigrate auctionEscrowInv
    [auctionV1ActiveState]

/-- **Kernel State-Migration Disproof (`0 sorryAx`)**: zeroing `escrowBalance`
during push→pull auction state migration breaks escrow coverage on active bids. -/
theorem buggy_auction_migration_breakage_disproved :
    ¬ (∀ s : AuctionState, auctionEscrowInv s = true →
        auctionEscrowInv (buggyAuctionPushToPullMigrate s) = true) := by
  cases h : buggyAuctionMigration? with
  | some w =>
      exact Relational.verifyMigrationBreakage_disproves_preservation
        auctionEscrowInv buggyAuctionPushToPullMigrate auctionEscrowInv w
        (Relational.searchMigrationBreakage_sound auctionEscrowInv buggyAuctionPushToPullMigrate auctionEscrowInv
          [auctionV1ActiveState] w h)
  | none =>
      have hSome : buggyAuctionMigration?.isSome = true := by decide
      rw [h] at hSome; cases hSome

def buggyAuctionInterleavingProbe : Relational.InterleavingProbe :=
  Relational.InterleavingProbe.ofForwardStep "auction-grief-bid-frontrun" buggyAuctionOrderStep auctionOrderSafe
    [auctionInitState] [(.griefBid 10, .bid 20)] encodeAuctionState encodeAuctionAction

def hardenedAuctionInterleavingProbe : Relational.InterleavingProbe :=
  Relational.InterleavingProbe.ofForwardStep "auction-pull-bid-commute" hardenedAuctionOrderStep auctionOrderSafe
    [auctionInitState] [(.griefBid 10, .bid 20)] encodeAuctionState encodeAuctionAction

def buggyAuctionMigrationProbe : Relational.StateMigrationProbe :=
  Relational.StateMigrationProbe.ofMigration "auction-push-to-pull-escrow-drop"
    auctionEscrowInv buggyAuctionPushToPullMigrate auctionEscrowInv
    [auctionV1ActiveState] encodeAuctionState encodeAuctionState

def hardenedAuctionMigrationProbe : Relational.StateMigrationProbe :=
  Relational.StateMigrationProbe.ofMigration "auction-push-to-pull-safe"
    auctionEscrowInv id auctionEscrowInv
    hardenedAuctionFiniteStates encodeAuctionState encodeAuctionState

/-! ## 3c. `isomorphic-perturbation` Currency-Scale Equivariance -/

private def auctionIsoValid (p : Nat × Nat) : Bool := decide (p.1 > 0 && p.2 > 0)
private def auctionScaleIso (p : Nat × Nat) : Nat × Nat := (p.1 * 10, p.2 * 10)
private def buggyAuctionHardcodedFloor (p : Nat × Nat) : Bool :=
  decide (p.2 > p.1 && p.2 ≥ 100)
private def hardenedAuctionBidGate (p : Nat × Nat) : Bool := decide (p.2 > p.1)
private def auctionIsoSeeds : List (Nat × Nat) := [(10, 20), (50, 60), (20, 15)]
private def encodeAuctionBidPair (p : Nat × Nat) : Json :=
  Json.mkObj [("highestBid", Lean.toJson p.1), ("newBid", Lean.toJson p.2)]

private def buggyAuctionIso? : Option (Relational.IsomorphicWitness (Nat × Nat) Bool) :=
  Relational.searchIsomorphicBreakage auctionIsoValid buggyAuctionHardcodedFloor auctionScaleIso id (· == ·) auctionIsoSeeds

/-- **Kernel Isomorphic-Perturbation Disproof (`0 sorryAx`)**: a hardcoded
minimum-bid floor breaks currency-denomination scaling equivariance. -/
theorem buggy_auction_isomorphic_bid_scale_disproved :
    ¬ (∀ x, auctionIsoValid x = true →
        (buggyAuctionHardcodedFloor (auctionScaleIso x) == buggyAuctionHardcodedFloor x) = true) := by
  cases h : buggyAuctionIso? with
  | some w =>
      exact Relational.verifyIsomorphicBreakage_disproves_equivariance
        auctionIsoValid buggyAuctionHardcodedFloor auctionScaleIso id (· == ·) w
        (Relational.searchIsomorphicBreakage_sound auctionIsoValid buggyAuctionHardcodedFloor auctionScaleIso id (· == ·) auctionIsoSeeds w h)
  | none =>
      have hSome : buggyAuctionIso?.isSome = true := by decide
      rw [h] at hSome; cases hSome

def buggyAuctionIsomorphicProbe : Relational.IsomorphicProbe :=
  Relational.IsomorphicProbe.ofEquivariance "auction-hardcoded-bid-floor"
    auctionIsoValid buggyAuctionHardcodedFloor auctionScaleIso id (· == ·) auctionIsoSeeds
    encodeAuctionBidPair Json.bool

def hardenedAuctionIsomorphicProbe : Relational.IsomorphicProbe :=
  Relational.IsomorphicProbe.ofEquivariance "auction-scale-equivariant-bid"
    auctionIsoValid hardenedAuctionBidGate auctionScaleIso id (· == ·) auctionIsoSeeds
    encodeAuctionBidPair Json.bool

/-! ## 4. Dynamic JSON-POO Adversarial Refutation Pipeline -/

def auctionChallengeOverlay : Json :=
  Json.mkObj
    [ ("pipelineName", .str "financial-services.auction-griefing.adversarial"),
      ("maxDepth", .num 6),
      ("maxExpanded", .num 256),
      ("prototypes+", .arr #[
        .str "design-challenge",
        .str "overlay-backward",
        .str "inductive-gap",
        .str "griefing-liveness",
        .str "assumption-stress",
        .str "interleaving-schedule",
        .str "state-migration",
        .str "isomorphic-perturbation",
        .str "non-interference",
        .str "witness-replay",
        .str "monotonic-evolution" ]),
      ("tags+", .arr #[.str "dafny-hard-cases", .str "push-pull-griefing", .str "adversarial-refutation", .str "hyperproperty-non-interference", .str "differential-witness-replay", .str "kernel-guarded-rsi"]),
      ("params", Json.mkObj
        [ ("overlayBackward", Json.mkObj
            [ ("minDepth", .num 6),
              ("minExpanded", .num 256),
              ("extraThreats", .arr #[.str "push-refund-grief-lock"]),
              ("escalateToQuint", .bool true),
              ("recommendedQuintSamples", .num 15000) ]) ]) ]

private def auctionNiLowEq (a b : Nat × Nat) : Bool := a.1 == b.1
private def buggySealedBidCommit (p : Nat × Nat) : Bool := decide (p.1 > p.2)
private def hardenedSealedBidCommit (p : Nat × Nat) : Bool := decide (p.1 > 0)
private def auctionNiPairs : List ((Nat × Nat) × (Nat × Nat)) := [((100, 50), (100, 150)), ((80, 10), (80, 120))]

/-- Kernel 2-safety disproof: leaking a rival bidder's sealed secret bid (`p.2`)
through the commit-phase acceptance verdict breaks non-interference. -/
theorem buggy_auction_sealed_bid_nonInterference_disproved :
    ¬ (∀ i1 i2, auctionNiLowEq i1 i2 = true →
        (buggySealedBidCommit (id i1) == buggySealedBidCommit (id i2)) = true) := by
  cases h : Hyperproperty.searchBreakage auctionNiLowEq id buggySealedBidCommit (· == ·) auctionNiPairs with
  | some w =>
      exact Hyperproperty.verifyBreakage_disproves_nonInterference
        auctionNiLowEq id buggySealedBidCommit (· == ·) w
        (Hyperproperty.searchBreakage_sound auctionNiLowEq id buggySealedBidCommit (· == ·) auctionNiPairs w h)
  | none =>
      have hSome : (Hyperproperty.searchBreakage auctionNiLowEq id buggySealedBidCommit (· == ·) auctionNiPairs).isSome = true := by decide
      rw [h] at hSome; cases hSome

private def encAuctionNiIn (p : Nat × Nat) : Json :=
  Json.mkObj [("publicCommitDeposit", Lean.toJson p.1), ("rivalSecretBid", Lean.toJson p.2)]

def buggyAuctionNonInterferenceProbe : Hyperproperty.NonInterferenceProbe :=
  Hyperproperty.NonInterferenceProbe.ofStepPair "auction-sealed-bid-commit-leak"
    auctionNiLowEq id buggySealedBidCommit (· == ·) auctionNiPairs encAuctionNiIn Json.bool

def hardenedAuctionNonInterferenceProbe : Hyperproperty.NonInterferenceProbe :=
  Hyperproperty.NonInterferenceProbe.ofStepPair "auction-sealed-bid-non-interference"
    auctionNiLowEq id hardenedSealedBidCommit (· == ·) auctionNiPairs encAuctionNiIn Json.bool

private def buggyAuctionHostBidAccept (p : Nat × Nat) : Bool :=
  if p == (20, 15) then false else decide (p.2 > p.1 || p.2 == p.1)

private def auctionReplayHeldOutCases : List ((Nat × Nat) × Bool) :=
  [((10, 20), true), ((20, 20), true), ((20, 15), true)]

/-- Kernel differential replay disproof: an auction host patch rejecting `(20, 15)`
yet accepting a tied bid `(20, 20)` disproves host-to-spec refinement. -/
theorem buggy_auction_host_replay_disproved :
    ¬ (∀ x, auctionIsoValid x = true →
        (buggyAuctionHostBidAccept x == hardenedAuctionBidGate x) = true) := by
  let w : Replay.DifferentialWitness (Nat × Nat) Bool :=
    { input := (20, 20), expectedOut := false, hostOut := true }
  exact Replay.verifyDivergence_disproves_refinement
    auctionIsoValid hardenedAuctionBidGate buggyAuctionHostBidAccept (· == ·) w rfl (by decide)

def buggyAuctionReplayProbe : Replay.ReplayProbe :=
  Replay.ReplayProbe.ofHostFn "auction-host-incomplete-bid-patch"
    auctionIsoValid hardenedAuctionBidGate buggyAuctionHostBidAccept (· == ·) 2
    auctionReplayHeldOutCases encodeAuctionBidPair Json.bool

def hardenedAuctionReplayProbe : Replay.ReplayProbe :=
  Replay.ReplayProbe.ofHostFn "auction-host-differential-replay"
    auctionIsoValid hardenedAuctionBidGate hardenedAuctionBidGate (· == ·) 2
    auctionReplayHeldOutCases encodeAuctionBidPair Json.bool

private def auctionKernelDigest : String := "sha256:vps-auction-kernel-v1"
private def auctionFloorGen0 : LeanPoo.Evolution.GenerationFloor :=
  { minDepth := 6, minExpanded := 256, minHeldOut := 2, requiredPrototypes := ["witness-replay"] }
private def auctionFloorGen1 : LeanPoo.Evolution.GenerationFloor :=
  { minDepth := 10, minExpanded := 512, minHeldOut := 3,
    requiredPrototypes := ["witness-replay", "monotonic-evolution"] }

private def hardenedAuctionEvolutionStep : LeanPoo.Evolution.EvolutionStep :=
  { generation := 1
    boundary := { kernelDigestBefore := auctionKernelDigest, kernelDigestAfter := auctionKernelDigest }
    floorBefore := auctionFloorGen0
    floorAfter := auctionFloorGen1
    priorArchive := [{ defectId := "auction-push-grief-lock", kernelCertified := true, eliminatedAfter := true }]
    newlyDiscovered := [{ defectId := "auction-replay-equal-bid", kernelCertified := true, eliminatedAfter := true }]
    newlyRepairedCount := 1 }

private def buggyAuctionRegressedStep : LeanPoo.Evolution.EvolutionStep :=
  { hardenedAuctionEvolutionStep with
    priorArchive := [{ defectId := "auction-push-grief-lock", kernelCertified := true, eliminatedAfter := false }] }

/-- Kernel RSI anti-regression disproof: reintroducing a previously eliminated
push-refund griefing defect is blocked from acceptance and `EvolutionGraph` admission. -/
theorem buggy_auction_evolution_regression_disproved :
    LeanPoo.Evolution.adjudicateEvolution buggyAuctionRegressedStep ≠ .improved ∧
    ∀ g' : LeanPoo.Evolution.EvolutionGraph,
      ({ rootId := "auc-gen-0"
         nodes := [{ nodeId := "auc-gen-0", kernelDigest := auctionKernelDigest, floor := auctionFloorGen0 }]
         edges := [] } : LeanPoo.Evolution.EvolutionGraph).admitEdge
        { nodeId := "auc-gen-1", parentId? := some "auc-gen-0", generation := 1,
          kernelDigest := auctionKernelDigest, floor := auctionFloorGen1 }
        { fromId := "auc-gen-0", toId := "auc-gen-1", step := buggyAuctionRegressedStep } ≠ .admitted g' := by
  have hReg : LeanPoo.Evolution.adjudicateEvolution buggyAuctionRegressedStep ≠ .improved :=
    LeanPoo.Evolution.adjudicateEvolution_rejects_regression buggyAuctionRegressedStep
      { defectId := "auction-push-grief-lock", kernelCertified := true, eliminatedAfter := false }
      List.mem_cons_self rfl
  exact ⟨hReg, LeanPoo.Evolution.admitEdge_rejects_non_improved _ _ _ hReg⟩

def buggyAuctionEvolutionProbe : LeanPoo.Evolution.EvolutionProbe :=
  LeanPoo.Evolution.EvolutionProbe.ofStep "auction-regressed-rsi-step" buggyAuctionRegressedStep

def hardenedAuctionEvolutionProbe : LeanPoo.Evolution.EvolutionProbe :=
  LeanPoo.Evolution.EvolutionProbe.ofStep "auction-monotonic-rsi-ratchet" hardenedAuctionEvolutionStep

private def mkAuctionTarget (name : String)
    (dProbes : List Strengthening.DesignChallengeProbe)
    (oProbes : List OverlayBackwardProbe)
    (ctiPs : List Inductive.CtiProbe)
    (griefPs : List Inductive.GriefingProbe)
    (asmPs : List Inductive.AssumptionStressProbe)
    (interPs : List Relational.InterleavingProbe)
    (migPs : List Relational.StateMigrationProbe)
    (isoPs : List Relational.IsomorphicProbe)
    (niPs : List Hyperproperty.NonInterferenceProbe)
    (repPs : List Replay.ReplayProbe)
    (evoPs : List LeanPoo.Evolution.EvolutionProbe) : Target :=
  { name := name
    positiveWitnesses := [("reachable-states-nonempty", !hardenedAuctionFiniteStates.isEmpty)]
    backwardProbes := [BackwardProbe.ofOptionSearch "base-conservation-ok" (fun _ _ => none)]
    overlayBackwardProbes := oProbes
    mutants := [{ name := "push-refund-grief-mutant", mandatory := true, killed := true }]
    designChallenges := dProbes
    ctiProbes := ctiPs
    griefingProbes := griefPs
    assumptionStressProbes := asmPs
    interleavingProbes := interPs
    migrationProbes := migPs
    isomorphicProbes := isoPs
    nonInterferenceProbes := niPs
    replayProbes := repPs
    evolutionProbes := evoPs }

def auctionPipelineAuditOk : Bool :=
  let buggyRejected :=
    match runJsonPrototypeChain defaultPipeline
        (mkAuctionTarget "buggy-push-auction"
          [hardenedAuctionLivenessProbe] [buggyAuctionLadderProbe]
          [buggyAuctionCtiProbe] [buggyAuctionGriefProbe] [buggyAuctionAssumptionProbe]
          [buggyAuctionInterleavingProbe] [buggyAuctionMigrationProbe] [buggyAuctionIsomorphicProbe]
          [buggyAuctionNonInterferenceProbe] [buggyAuctionReplayProbe] [buggyAuctionEvolutionProbe])
        [auctionChallengeOverlay] defaultScheduleRegistry with
    | .ok rep =>
        !rep.overallPassed &&
        (rep.results.filter fun s => !s.verdict.isPassed).length == 10
    | .error _ => false
  let hardenedAccepted :=
    match runJsonPrototypeChain defaultPipeline
        (mkAuctionTarget "hardened-pull-auction"
          [hardenedAuctionLivenessProbe] [hardenedAuctionLadderProbe]
          [hardenedAuctionCtiProbe] [hardenedAuctionGriefProbe] [hardenedAuctionAssumptionProbe]
          [hardenedAuctionInterleavingProbe] [hardenedAuctionMigrationProbe] [hardenedAuctionIsomorphicProbe]
          [hardenedAuctionNonInterferenceProbe] [hardenedAuctionReplayProbe] [hardenedAuctionEvolutionProbe])
        [auctionChallengeOverlay] defaultScheduleRegistry with
    | .ok rep =>
        rep.overallPassed &&
        rep.results.any (fun s => s.name == "overlay-backward") &&
        rep.results.any (fun s => s.name == "inductive-gap") &&
        rep.results.any (fun s => s.name == "griefing-liveness") &&
        rep.results.any (fun s => s.name == "assumption-stress") &&
        rep.results.any (fun s => s.name == "interleaving-schedule") &&
        rep.results.any (fun s => s.name == "state-migration") &&
        rep.results.any (fun s => s.name == "isomorphic-perturbation") &&
        rep.results.any (fun s => s.name == "non-interference") &&
        rep.results.any (fun s => s.name == "witness-replay") &&
        rep.results.any (fun s => s.name == "monotonic-evolution")
    | .error _ => false
  buggyRejected && hardenedAccepted

end VerticalPooSpec.Production.FinancialServices.AuctionGriefingFixture
