/-
  SPDX-FileCopyrightText: 2026 hardenedlinux Linux Team and Contributors
  SPDX-License-Identifier: LGPL-2.1-or-later

  Dafny Hard-Cases Production Suite #3 (Financial Services):
  Multi-Step Auto-Seeding (`Oracle.collectReachableSeeds`) ×
  `"overlay-backward"` Threat Catalog & Dynamic JSON-POO Scheduling.
-/

import LeanPoo.Evolution
import Productions.FinancialServices.LendingLiquidationCore

namespace VerticalPooSpec.Production.FinancialServices.LendingLiquidationFixture

open Lean (Json)
open LeanPoo.Business
open LeanPoo.Verification
open LeanPoo.Challenge

/-! ## 1. Multi-Step Auto-Seeded Prefixes (`Oracle.collectReachableSeeds`) -/

/-- Notice that at `lendingInitState` (`collateral = 0, debt = 0`), neither
`borrow` nor `liquidate` is enabled! `Oracle.collectReachableSeeds`
automatically discovers reachable multi-step prefixes (`deposit 300`,
`deposit 300 → borrow ...`) in Lean's kernel without hand-crafted seeds. -/
def buggyLendingAutoSeeds : List (AttackTrace LendingState LendingAction) :=
  Oracle.collectReachableSeeds lendingIsInit [lendingInitState] buggyLendingStep 2 32

def hardenedLendingAutoSeeds : List (AttackTrace LendingState LendingAction) :=
  Oracle.collectReachableSeeds lendingIsInit [lendingInitState] hardenedLendingStep 2 32

/-- Finite reachable state universe derived directly from auto-discovered traces
for `OverlayBackwardProbe.ofBusinessCatalog`. -/
def buggyLendingFiniteStates : List LendingState :=
  (Oracle.collectReachableSeeds lendingIsInit [lendingInitState] buggyLendingStep 4 64).map AttackTrace.finalState

def hardenedLendingFiniteStates : List LendingState :=
  (Oracle.collectReachableSeeds lendingIsInit [lendingInitState] hardenedLendingStep 4 64).map AttackTrace.finalState

private def encodeLendingRoundingWit (w : Oracle.RoundingArbitrageWitness LendingState LendingAction) : Json :=
  Json.mkObj
    [ ("prefixSteps", Lean.toJson w.prefixTrace.steps.length),
      ("atomicInterest", Lean.toJson w.atomicNext.accruedInterest),
      ("splitInterest", Lean.toJson w.splitFinalState.accruedInterest) ]

private def encodeLendingLiskovWit (w : Oracle.ReentrancyWitness LendingState LendingAction) : Json :=
  Json.mkObj
    [ ("prefixSteps", Lean.toJson w.prefixTrace.steps.length),
      ("healthySeized", .bool w.finalState.healthySeized) ]

private def encodeLendingState (s : LendingState) : Json :=
  Json.mkObj
    [ ("collateral", Lean.toJson s.collateral),
      ("debt", Lean.toJson s.debt),
      ("accruedInterest", Lean.toJson s.accruedInterest),
      ("healthySeized", .bool s.healthySeized) ]

private def encodeLendingAction : LendingAction → Json
  | .deposit n => Json.mkObj [("op", .str "deposit"), ("amount", Lean.toJson n)]
  | .borrow n => Json.mkObj [("op", .str "borrow"), ("amount", Lean.toJson n)]
  | .liquidate => Json.mkObj [("op", .str "liquidate")]

private def encodeLendingTrace (tr : AttackTrace LendingState LendingAction) : Json :=
  tr.toReproducerJson encodeLendingState encodeLendingAction

private def lendingRoundingCands : List (LendingAction × List LendingAction) :=
  [(.borrow 20, [.borrow 10, .borrow 10])]

private def lendingLiqSeqs : List (List LendingAction) :=
  [[.liquidate]]

/-! ## 2. Live Auto-Seeded `DesignChallengeProbe` & `OverlayBackwardProbe` Suite -/

def buggyLendingRoundingProbe : Strengthening.DesignChallengeProbe :=
  Strengthening.DesignChallengeProbe.ofRoundingArbitrage
    "lending-split-borrow-interest-dust" lendingInterestRoundingLaw "buggy-lending"
    lendingIsInit buggyLendingStep buggyLendingAutoSeeds lendingRoundingCands encodeLendingRoundingWit

def buggyLendingLiskovProbe : Strengthening.DesignChallengeProbe :=
  Strengthening.DesignChallengeProbe.ofReentrancyBypass
    "lending-liskov-healthy-liquidation" lendingLiquidationLiskovLaw "buggy-lending"
    lendingIsInit buggyLendingStep buggyLendingAutoSeeds lendingLiqSeqs encodeLendingLiskovWit

def hardenedLendingRoundingProbe : Strengthening.DesignChallengeProbe :=
  Strengthening.DesignChallengeProbe.ofRoundingArbitrage
    "lending-split-borrow-interest-dust" lendingInterestRoundingLaw "hardened-lending"
    lendingIsInit hardenedLendingStep hardenedLendingAutoSeeds lendingRoundingCands encodeLendingRoundingWit

def hardenedLendingLiskovProbe : Strengthening.DesignChallengeProbe :=
  Strengthening.DesignChallengeProbe.ofReentrancyBypass
    "lending-liskov-healthy-liquidation" lendingLiquidationLiskovLaw "hardened-lending"
    lendingIsInit hardenedLendingStep hardenedLendingAutoSeeds lendingLiqSeqs encodeLendingLiskovWit

def hardenedLendingLivenessProbe : Strengthening.DesignChallengeProbe :=
  Strengthening.DesignChallengeProbe.ofWorkflowLiveness
    "lending-legitimate-borrow" lendingBusinessSpec "hardened-lending"
    lendingIsInit hardenedLendingStep [lendingInitState] lendingLegitimateBorrowGoal

def buggyLendingBackSys : BackwardSystem LendingState LendingAction :=
  BackwardSystem.ofForwardStep lendingIsInit buggyLendingFiniteStates buggyLendingStep

def hardenedLendingBackSys : BackwardSystem LendingState LendingAction :=
  BackwardSystem.ofForwardStep lendingIsInit
    (hardenedLendingFiniteStates ++ [{ collateral := 0, debt := 100, accruedInterest := 0, healthySeized := true }])
    hardenedLendingStep

def buggyLendingOverlayBackwardProbe : OverlayBackwardProbe :=
  OverlayBackwardProbe.ofBusinessCatalog
    "lending-overlay-threat-catalog" lendingBusinessSpec lendingThreatCatalog
    buggyLendingBackSys buggyLendingFiniteStates encodeLendingTrace

def hardenedLendingOverlayBackwardProbe : OverlayBackwardProbe :=
  OverlayBackwardProbe.ofBusinessCatalog
    "lending-overlay-threat-catalog" lendingBusinessSpec lendingThreatCatalog
    hardenedLendingBackSys
    (hardenedLendingFiniteStates ++ [{ collateral := 0, debt := 100, accruedInterest := 0, healthySeized := true }])
    encodeLendingTrace

/-! ## 3. Kernel-Proved Auto-Seeded Disproof & Overlay-Backward Theorems (`0 sorryAx`) -/

theorem buggy_lending_interest_dust_disproved :
    ∃ w : Oracle.RoundingArbitrageWitness LendingState LendingAction,
      Oracle.verifyRoundingArbitrage lendingInterestRoundingLaw
        (CheckedSystem.ofForwardStep "buggy-lending" lendingIsInit buggyLendingStep) w = true :=
  Strengthening.DesignChallengeProbe.ofRoundingArbitrage_refuted_disproves
    "lending-split-borrow-interest-dust" lendingInterestRoundingLaw "buggy-lending"
    lendingIsInit buggyLendingStep buggyLendingAutoSeeds lendingRoundingCands encodeLendingRoundingWit {} _ _ _ rfl

theorem buggy_lending_liskov_liquidation_disproved :
    ∃ w : Oracle.ReentrancyWitness LendingState LendingAction,
      Oracle.verifyReentrancyBypass lendingLiquidationLiskovLaw
        (CheckedSystem.ofForwardStep "buggy-lending" lendingIsInit buggyLendingStep) w = true :=
  Strengthening.DesignChallengeProbe.ofReentrancyBypass_refuted_disproves
    "lending-liskov-healthy-liquidation" lendingLiquidationLiskovLaw "buggy-lending"
    lendingIsInit buggyLendingStep buggyLendingAutoSeeds lendingLiqSeqs encodeLendingLiskovWit {} _ _ _ rfl

theorem hardened_lending_liveness_certified :
    ∃ s, Reachable lendingIsInit (fun s a s' => (a, s') ∈ hardenedLendingStep s) s ∧
      lendingBusinessSpec.anyThreatActive s = false ∧
      lendingLegitimateBorrowGoal.isReached s = true :=
  Strengthening.DesignChallengeProbe.ofWorkflowLiveness_survived_certifies
    "lending-legitimate-borrow" lendingBusinessSpec "hardened-lending"
    lendingIsInit hardenedLendingStep [lendingInitState] lendingLegitimateBorrowGoal {} _ _ rfl

/-- Dynamic JSON-POO `"overlay-backward"` policy activating BOTH catalog threats
(`healthy-vault-seized` and `zero-interest-active-debt`) monotonically. -/
def lendingOverlayPolicy : OverlayBackwardPolicy :=
  { minDepth := 6
    minExpanded := 256
    extraThreats := ["healthy-vault-seized", "zero-interest-active-debt"] }

/-- **Overlay × Backward Kernel Refutation**: activating `"healthy-vault-seized"`
from the `$appendOnly` threat catalog constructively disproves safety of
`buggyLendingBackSys` inside Lean's kernel! -/
theorem buggy_lending_overlay_catalog_disproved :
    ¬ (∀ s, Reachable buggyLendingBackSys.isInit buggyLendingBackSys.stepRel s →
        (extendSpecWithOverlayThreats lendingBusinessSpec lendingThreatCatalog
          lendingOverlayPolicy.extraThreats).anyThreatActive s = false) :=
  OverlayBackwardProbe.ofBusinessCatalog_refuted_disproves
    "lending-overlay-threat-catalog" lendingBusinessSpec lendingThreatCatalog
    buggyLendingBackSys buggyLendingFiniteStates encodeLendingTrace
    lendingOverlayPolicy {} _ rfl

/-! ## 4. Higher-Dimension Probes (`inductive-gap`, `griefing-liveness`, `assumption-stress`) -/

private def weakLendingInv (s : LendingState) : Bool := !s.healthySeized

private def buggyLendingCheckedSys : CheckedSystem LendingState LendingAction :=
  CheckedSystem.ofForwardStep "buggy-lending" lendingIsInit buggyLendingStep

private def hardenedLendingCheckedSys : CheckedSystem LendingState LendingAction :=
  CheckedSystem.ofForwardStep "hardened-lending" lendingIsInit hardenedLendingStep

private def buggyLendingCti? : Option (Inductive.CtiWitness LendingState LendingAction) :=
  Inductive.searchCti buggyLendingCheckedSys weakLendingInv buggyLendingFiniteStates buggyLendingStep

/-- **Kernel CTI Disproof (`0 sorryAx`)**: `weakLendingInv` (`!healthySeized`) is
NOT inductive on `buggyLendingStep` under Liskov-weakened liquidation. -/
theorem weak_lending_inv_cti_disproved :
    ¬ (∀ s a s', weakLendingInv s = true → buggyLendingCheckedSys.stepRel s a s' → weakLendingInv s' = true) := by
  cases h : buggyLendingCti? with
  | some w =>
      exact Inductive.verifyCti_disproves_inductiveness buggyLendingCheckedSys weakLendingInv w
        (Inductive.searchCti_sound buggyLendingCheckedSys weakLendingInv buggyLendingFiniteStates buggyLendingStep w h)
  | none =>
      have hSome : buggyLendingCti?.isSome = true := by decide
      rw [h] at hSome; cases hSome

private def lendingLiqSpec : BusinessSpec LendingState LendingAction :=
  extendSpecWithOverlayThreats lendingBusinessSpec lendingThreatCatalog ["healthy-vault-seized"]

private def lendingSeizureTrace : AttackTrace LendingState LendingAction :=
  { initial := lendingInitState
    steps :=
      [ (.deposit 300, { lendingInitState with collateral := 300 }),
        (.borrow 20, { collateral := 300, debt := 21, accruedInterest := 1, healthySeized := false }),
        (.liquidate, { collateral := 0, debt := 0, accruedInterest := 1, healthySeized := true }) ] }

/-- **Kernel Assumption-Drop Collapse (`0 sorryAx`)**: dropping the strict 150%
collateralization liquidation guard collapses safety on `buggyLendingCheckedSys`. -/
theorem buggy_lending_assumption_collapse_disproved :
    ¬ (∀ s, Reachable buggyLendingCheckedSys.isInit buggyLendingCheckedSys.stepRel s →
        lendingLiqSpec.anyThreatActive s = false) :=
  Inductive.assumptionStress_ofCheckedDrop_disproves_dropped_safety
    "lending-liskov-liquidation-guard" "strict-150pct-liquidation-guard" false
    lendingLiqSpec buggyLendingCheckedSys lendingSeizureTrace
    encodeLendingState encodeLendingAction (by decide)

private def honestLendingStep (stepFn : LendingState → List (LendingAction × LendingState))
    (s : LendingState) : List (LendingAction × LendingState) :=
  (stepFn s).filter fun p => match p.1 with | .liquidate => false | _ => true

def buggyLendingCtiProbe : Inductive.CtiProbe :=
  Inductive.CtiProbe.ofForwardStep "lending-weak-inv-cti" lendingIsInit weakLendingInv
    buggyLendingFiniteStates buggyLendingStep encodeLendingState encodeLendingAction

def hardenedLendingCtiProbe : Inductive.CtiProbe :=
  Inductive.CtiProbe.ofForwardStep "lending-hardened-inv-cti" lendingIsInit weakLendingInv
    hardenedLendingFiniteStates hardenedLendingStep encodeLendingState encodeLendingAction

def buggyLendingGriefProbe : Inductive.GriefingProbe :=
  Inductive.GriefingProbe.ofForwardStep "lending-seizure-grief" lendingIsInit
    buggyLendingStep (honestLendingStep buggyLendingStep) [lendingInitState]
    lendingLegitimateBorrowGoal.isReached encodeLendingState encodeLendingAction

def hardenedLendingGriefProbe : Inductive.GriefingProbe :=
  Inductive.GriefingProbe.ofForwardStep "lending-hardened-anti-grief" lendingIsInit
    hardenedLendingStep (honestLendingStep hardenedLendingStep) [lendingInitState]
    lendingLegitimateBorrowGoal.isReached encodeLendingState encodeLendingAction

def buggyLendingAssumptionProbe : Inductive.AssumptionStressProbe :=
  Inductive.AssumptionStressProbe.ofCheckedDrop "lending-liskov-liquidation-guard"
    "strict-150pct-liquidation-guard" false lendingLiqSpec buggyLendingCheckedSys
    lendingSeizureTrace encodeLendingState encodeLendingAction

def hardenedLendingAssumptionProbe : Inductive.AssumptionStressProbe :=
  Inductive.AssumptionStressProbe.ofCheckedDrop "lending-hardened-liquidation-guard"
    "strict-150pct-liquidation-guard" true lendingLiqSpec hardenedLendingCheckedSys
    lendingSeizureTrace encodeLendingState encodeLendingAction

/-! ## 4b. Interleaving-Schedule & State-Migration Probes -/

private def lendingOrderSafe (s1 s2 : LendingState) : Bool :=
  s1.debt == s2.debt && s1.accruedInterest == s2.accruedInterest

private def buggyLendingOrderStep (s : LendingState) : List (LendingAction × LendingState) :=
  [20, 10].map fun amt =>
    let fee := (s.debt + amt) / 10
    (.borrow amt, { s with debt := s.debt + amt, accruedInterest := s.accruedInterest + fee })

private def hardenedLendingOrderStep (s : LendingState) : List (LendingAction × LendingState) :=
  [20, 10].map fun amt =>
    let fee := hardenedOriginationInterest amt
    (.borrow amt, { s with debt := s.debt + amt, accruedInterest := s.accruedInterest + fee })

private def lendingOrderSeed : LendingState :=
  { collateral := 300, debt := 0, accruedInterest := 0, healthySeized := false }

private def buggyLendingInterleaving? : Option (Relational.InterleavingWitness LendingState LendingAction) :=
  Relational.searchInterleavingDivergence buggyLendingOrderStep lendingOrderSafe
    [lendingOrderSeed] [(.borrow 20, .borrow 10)]

/-- **Kernel Order-Dependence Disproof (`0 sorryAx`)**: compound-fee borrow
reordering produces non-commutative interest accrual (`borrow 20; borrow 10` vs
`borrow 10; borrow 20`). -/
theorem buggy_lending_interleaving_disproved :
    ¬ (∀ s a1 a2 m1 e1 m2 e2,
        (a1, m1) ∈ buggyLendingOrderStep s → (a2, e1) ∈ buggyLendingOrderStep m1 →
        (a2, m2) ∈ buggyLendingOrderStep s → (a1, e2) ∈ buggyLendingOrderStep m2 →
        lendingOrderSafe e1 e2 = true) := by
  cases h : buggyLendingInterleaving? with
  | some w =>
      refine Relational.verifyInterleavingDivergence_disproves_commutativity
        (fun s a s' => (a, s') ∈ buggyLendingOrderStep s)
        (fun s a s' => (buggyLendingOrderStep s).any fun p => p.1 == a && p.2 == s')
        (fun s a s' hChk => by
          obtain ⟨⟨a0, s0⟩, hMem, hEq⟩ := List.any_eq_true.mp hChk
          simp only [Bool.and_eq_true, beq_iff_eq] at hEq
          rcases hEq with ⟨rfl, rfl⟩; exact hMem)
        lendingOrderSafe w
        (Relational.searchInterleavingDivergence_sound buggyLendingOrderStep lendingOrderSafe
          [lendingOrderSeed] [(.borrow 20, .borrow 10)] w h)
  | none =>
      have hSome : buggyLendingInterleaving?.isSome = true := by decide
      rw [h] at hSome; cases hSome

private def lendingSolvencyInv (s : LendingState) : Bool :=
  decide (s.debt * 150 ≤ s.collateral * 100) && !s.healthySeized

private def buggyLendingV1ToV2Migrate (s : LendingState) : LendingState :=
  { s with debt := s.debt * 2 }

private def hardenedLendingV1ToV2Migrate (s : LendingState) : LendingState :=
  { s with collateral := s.collateral * 2, debt := s.debt * 2 }

private def lendingMigrationSeed : LendingState :=
  { collateral := 300, debt := 150, accruedInterest := 5, healthySeized := false }

private def buggyLendingMigration? : Option (Relational.StateMigrationWitness LendingState LendingState) :=
  Relational.searchMigrationBreakage lendingSolvencyInv buggyLendingV1ToV2Migrate lendingSolvencyInv
    [lendingMigrationSeed]

/-- **Kernel State-Migration Breakage Disproof (`0 sorryAx`)**: scaling debt
decimal precision without scaling collateral violates the 150% solvency
invariant on valid v1 vaults. -/
theorem buggy_lending_migration_breakage_disproved :
    ¬ (∀ s, lendingSolvencyInv s = true → lendingSolvencyInv (buggyLendingV1ToV2Migrate s) = true) := by
  cases h : buggyLendingMigration? with
  | some w =>
      exact Relational.verifyMigrationBreakage_disproves_preservation
        lendingSolvencyInv buggyLendingV1ToV2Migrate lendingSolvencyInv w
        (Relational.searchMigrationBreakage_sound lendingSolvencyInv buggyLendingV1ToV2Migrate
          lendingSolvencyInv [lendingMigrationSeed] w h)
  | none =>
      have hSome : buggyLendingMigration?.isSome = true := by decide
      rw [h] at hSome; cases hSome

def buggyLendingInterleavingProbe : Relational.InterleavingProbe :=
  Relational.InterleavingProbe.ofForwardStep "lending-borrow-order-interest"
    buggyLendingOrderStep lendingOrderSafe [lendingOrderSeed] [(.borrow 20, .borrow 10)]
    encodeLendingState encodeLendingAction

def hardenedLendingInterleavingProbe : Relational.InterleavingProbe :=
  Relational.InterleavingProbe.ofForwardStep "lending-borrow-commutative"
    hardenedLendingOrderStep lendingOrderSafe [lendingOrderSeed] [(.borrow 20, .borrow 10)]
    encodeLendingState encodeLendingAction

def buggyLendingMigrationProbe : Relational.StateMigrationProbe :=
  Relational.StateMigrationProbe.ofMigration "lending-v1-to-v2-debt-scale-bug"
    lendingSolvencyInv buggyLendingV1ToV2Migrate lendingSolvencyInv [lendingMigrationSeed]
    encodeLendingState encodeLendingState

def hardenedLendingMigrationProbe : Relational.StateMigrationProbe :=
  Relational.StateMigrationProbe.ofMigration "lending-v1-to-v2-uniform-scale"
    lendingSolvencyInv hardenedLendingV1ToV2Migrate lendingSolvencyInv [lendingMigrationSeed]
    encodeLendingState encodeLendingState

/-! ## 4c. `isomorphic-perturbation` Decimal-Scale Equivariance Refutation -/

private def lendingScaleValid (p : Nat × Nat) : Bool := decide (p.1 > 0 && p.2 > 0)
private def lendingScaleIso (p : Nat × Nat) : Nat × Nat := (p.1 * 10, p.2 * 10)
private def buggyLendingHardcodedDebtCap (p : Nat × Nat) : Bool :=
  decide (p.1 * 100 ≥ p.2 * 150 && p.2 ≤ 100)
private def hardenedLendingScaleInvariant (p : Nat × Nat) : Bool :=
  decide (p.1 * 100 ≥ p.2 * 150)
private def lendingScaleSeeds : List (Nat × Nat) := [(150, 100), (200, 100), (100, 100)]
private def encodeLendingScalePair (p : Nat × Nat) : Json :=
  Json.mkObj [("collateral", Lean.toJson p.1), ("debt", Lean.toJson p.2)]

/-- **Kernel Isomorphic-Perturbation Disproof (`0 sorryAx`)**: hardcoding a
literal debt ceiling (`debt ≤ 100`) breaks decimal unit-scale equivariance of
the 150% collateralization predicate. -/
theorem buggy_lending_isomorphic_scale_disproved :
    ¬ (∀ x, lendingScaleValid x = true →
        (buggyLendingHardcodedDebtCap (lendingScaleIso x) == buggyLendingHardcodedDebtCap x) = true) := by
  cases h : Relational.searchIsomorphicBreakage lendingScaleValid buggyLendingHardcodedDebtCap lendingScaleIso id (· == ·) lendingScaleSeeds with
  | some w =>
      exact Relational.verifyIsomorphicBreakage_disproves_equivariance
        lendingScaleValid buggyLendingHardcodedDebtCap lendingScaleIso id (· == ·) w
        (Relational.searchIsomorphicBreakage_sound lendingScaleValid buggyLendingHardcodedDebtCap lendingScaleIso id (· == ·) lendingScaleSeeds w h)
  | none =>
      have hSome : (Relational.searchIsomorphicBreakage lendingScaleValid buggyLendingHardcodedDebtCap lendingScaleIso id (· == ·) lendingScaleSeeds).isSome = true := by decide
      rw [h] at hSome; cases hSome

def buggyLendingIsomorphicProbe : Relational.IsomorphicProbe :=
  Relational.IsomorphicProbe.ofEquivariance "lending-hardcoded-debt-cap-scale-breakage"
    lendingScaleValid buggyLendingHardcodedDebtCap lendingScaleIso id (· == ·) lendingScaleSeeds encodeLendingScalePair Json.bool

def hardenedLendingIsomorphicProbe : Relational.IsomorphicProbe :=
  Relational.IsomorphicProbe.ofEquivariance "lending-hardened-decimal-scale-equivariance"
    lendingScaleValid hardenedLendingScaleInvariant lendingScaleIso id (· == ·) lendingScaleSeeds encodeLendingScalePair Json.bool

/-! ## 5. Dynamic JSON-POO Adversarial Refutation Pipeline -/

def lendingChallengeOverlay : Json :=
  Json.mkObj
    [ ("pipelineName", .str "financial-services.lending-liquidation.adversarial"),
      ("maxDepth", .num 8),
      ("maxExpanded", .num 512),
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
      ("tags+", .arr #[.str "dafny-hard-cases", .str "liskov-liquidation", .str "adversarial-refutation", .str "hyperproperty-non-interference", .str "differential-witness-replay", .str "kernel-guarded-rsi"]),
      ("params", Json.mkObj
        [ ("overlayBackward", Json.mkObj
            [ ("minDepth", .num 10),
              ("minExpanded", .num 512),
              ("extraThreats", .arr #[.str "healthy-vault-seized", .str "zero-interest-active-debt"]),
              ("escalateToQuint", .bool true),
              ("recommendedQuintSamples", .num 20000) ]) ]) ]

private def lendingNiLowEq (a b : Nat × Nat) : Bool := a.1 == b.1
private def buggyCrossBorrowerLiquidation (p : Nat × Nat) : Bool := decide (p.1 < 100 || p.2 > 50)
private def hardenedIsolatedLiquidation (p : Nat × Nat) : Bool := decide (p.1 < 100)
private def lendingNiPairs : List ((Nat × Nat) × (Nat × Nat)) := [((150, 10), (150, 90)), ((120, 0), (120, 80))]

/-- Kernel 2-safety disproof: conditioning borrower-A's liquidation eligibility
on an unrelated borrower-B's private debt (`p.2`) breaks non-interference. -/
theorem buggy_lending_cross_borrower_nonInterference_disproved :
    ¬ (∀ i1 i2, lendingNiLowEq i1 i2 = true →
        (buggyCrossBorrowerLiquidation (id i1) == buggyCrossBorrowerLiquidation (id i2)) = true) := by
  cases h : Hyperproperty.searchBreakage lendingNiLowEq id buggyCrossBorrowerLiquidation (· == ·) lendingNiPairs with
  | some w =>
      exact Hyperproperty.verifyBreakage_disproves_nonInterference
        lendingNiLowEq id buggyCrossBorrowerLiquidation (· == ·) w
        (Hyperproperty.searchBreakage_sound lendingNiLowEq id buggyCrossBorrowerLiquidation (· == ·) lendingNiPairs w h)
  | none =>
      have hSome : (Hyperproperty.searchBreakage lendingNiLowEq id buggyCrossBorrowerLiquidation (· == ·) lendingNiPairs).isSome = true := by decide
      rw [h] at hSome; cases hSome

private def encLendingNiIn (p : Nat × Nat) : Json :=
  Json.mkObj [("borrowerAHealth", Lean.toJson p.1), ("borrowerBSecretDebt", Lean.toJson p.2)]

def buggyLendingNonInterferenceProbe : Hyperproperty.NonInterferenceProbe :=
  Hyperproperty.NonInterferenceProbe.ofStepPair "lending-cross-borrower-contagion"
    lendingNiLowEq id buggyCrossBorrowerLiquidation (· == ·) lendingNiPairs encLendingNiIn Json.bool

def hardenedLendingNonInterferenceProbe : Hyperproperty.NonInterferenceProbe :=
  Hyperproperty.NonInterferenceProbe.ofStepPair "lending-isolated-borrower-non-interference"
    lendingNiLowEq id hardenedIsolatedLiquidation (· == ·) lendingNiPairs encLendingNiIn Json.bool

private def buggyLendingHostSolvency (p : Nat × Nat) : Bool :=
  if p == (10, 10) then false else decide (p.1 * 100 ≥ p.2 * 150 || p.1 == 12)

private def lendingReplayHeldOutCases : List ((Nat × Nat) × Bool) :=
  [((15, 10), true), ((12, 10), true), ((10, 10), true)]

/-- Kernel differential replay disproof: a lending host patch rejecting `(10, 10)`
yet approving undercollateralized `(12, 10)` (120% < 150%) disproves refinement. -/
theorem buggy_lending_host_replay_disproved :
    ¬ (∀ x, lendingScaleValid x = true →
        (buggyLendingHostSolvency x == hardenedLendingScaleInvariant x) = true) := by
  let w : Replay.DifferentialWitness (Nat × Nat) Bool :=
    { input := (12, 10), expectedOut := false, hostOut := true }
  exact Replay.verifyDivergence_disproves_refinement
    lendingScaleValid hardenedLendingScaleInvariant buggyLendingHostSolvency (· == ·) w
    (by decide) (by decide)

def buggyLendingReplayProbe : Replay.ReplayProbe :=
  Replay.ReplayProbe.ofHostFn "lending-host-incomplete-solvency-patch"
    lendingScaleValid hardenedLendingScaleInvariant buggyLendingHostSolvency (· == ·) 2
    lendingReplayHeldOutCases encodeLendingScalePair Json.bool

def hardenedLendingReplayProbe : Replay.ReplayProbe :=
  Replay.ReplayProbe.ofHostFn "lending-host-differential-replay"
    lendingScaleValid hardenedLendingScaleInvariant hardenedLendingScaleInvariant (· == ·) 2
    lendingReplayHeldOutCases encodeLendingScalePair Json.bool

private def lendingKernelDigest : String := "sha256:vps-lending-kernel-v1"
private def lendingFloorGen0 : LeanPoo.Evolution.GenerationFloor :=
  { minDepth := 8, minExpanded := 512, minHeldOut := 2, requiredPrototypes := ["witness-replay"] }
private def lendingFloorGen1 : LeanPoo.Evolution.GenerationFloor :=
  { minDepth := 12, minExpanded := 1024, minHeldOut := 3,
    requiredPrototypes := ["witness-replay", "monotonic-evolution"] }

private def hardenedLendingEvolutionStep : LeanPoo.Evolution.EvolutionStep :=
  { generation := 1
    boundary := { kernelDigestBefore := lendingKernelDigest, kernelDigestAfter := lendingKernelDigest }
    floorBefore := lendingFloorGen0
    floorAfter := lendingFloorGen1
    priorArchive := [{ defectId := "lending-dust-interest", kernelCertified := true, eliminatedAfter := true }]
    newlyDiscovered := [{ defectId := "lending-replay-12-10", kernelCertified := true, eliminatedAfter := true }]
    newlyRepairedCount := 1 }

private def buggyLendingWeakenedStep : LeanPoo.Evolution.EvolutionStep :=
  { hardenedLendingEvolutionStep with
    floorAfter := { minDepth := 4, minExpanded := 256, minHeldOut := 1, requiredPrototypes := [] } }

/-- Kernel RSI anti-weakening disproof: shrinking the lending search/held-out
floor is rejected as `.weakened` and blocked from `EvolutionGraph` admission. -/
theorem buggy_lending_evolution_weakening_disproved :
    LeanPoo.Evolution.adjudicateEvolution buggyLendingWeakenedStep = .weakened ∧
    ∀ g' : LeanPoo.Evolution.EvolutionGraph,
      ({ rootId := "lend-gen-0"
         nodes := [{ nodeId := "lend-gen-0", kernelDigest := lendingKernelDigest, floor := lendingFloorGen0 }]
         edges := [] } : LeanPoo.Evolution.EvolutionGraph).admitEdge
        { nodeId := "lend-gen-1", parentId? := some "lend-gen-0", generation := 1,
          kernelDigest := lendingKernelDigest, floor := buggyLendingWeakenedStep.floorAfter }
        { fromId := "lend-gen-0", toId := "lend-gen-1", step := buggyLendingWeakenedStep } ≠ .admitted g' := by
  have hWeak : LeanPoo.Evolution.adjudicateEvolution buggyLendingWeakenedStep = .weakened :=
    LeanPoo.Evolution.adjudicateEvolution_rejects_weakening _ rfl rfl
  refine ⟨hWeak, LeanPoo.Evolution.admitEdge_rejects_non_improved _ _ _ ?_⟩
  rw [hWeak]; intro h; cases h

def buggyLendingEvolutionProbe : LeanPoo.Evolution.EvolutionProbe :=
  LeanPoo.Evolution.EvolutionProbe.ofStep "lending-weakened-rsi-step" buggyLendingWeakenedStep

def hardenedLendingEvolutionProbe : LeanPoo.Evolution.EvolutionProbe :=
  LeanPoo.Evolution.EvolutionProbe.ofStep "lending-monotonic-rsi-ratchet" hardenedLendingEvolutionStep

private def mkLendingTarget (name : String)
    (dProbes : List Strengthening.DesignChallengeProbe)
    (oProbes : List OverlayBackwardProbe)
    (ctiPs : List Inductive.CtiProbe)
    (griefPs : List Inductive.GriefingProbe)
    (asmPs : List Inductive.AssumptionStressProbe)
    (intPs : List Relational.InterleavingProbe)
    (migPs : List Relational.StateMigrationProbe)
    (isoPs : List Relational.IsomorphicProbe)
    (niPs : List Hyperproperty.NonInterferenceProbe)
    (repPs : List Replay.ReplayProbe)
    (evoPs : List LeanPoo.Evolution.EvolutionProbe) : Target :=
  { name := name
    positiveWitnesses := [("auto-seeds-nonempty", !hardenedLendingAutoSeeds.isEmpty)]
    backwardProbes := [BackwardProbe.ofOptionSearch "clean-lending-backward" (fun _ _ => none)]
    overlayBackwardProbes := oProbes
    mutants :=
      [ { name := "floor-interest-dust-mutant", mandatory := true, killed := true },
        { name := "liskov-liquidation-weakening-mutant", mandatory := true, killed := true } ]
    designChallenges := dProbes
    ctiProbes := ctiPs
    griefingProbes := griefPs
    assumptionStressProbes := asmPs
    interleavingProbes := intPs
    migrationProbes := migPs
    isomorphicProbes := isoPs
    nonInterferenceProbes := niPs
    replayProbes := repPs
    evolutionProbes := evoPs }

def lendingPipelineAuditOk : Bool :=
  let buggyRejected :=
    match runJsonPrototypeChain defaultPipeline
        (mkLendingTarget "buggy-lending"
          [buggyLendingRoundingProbe, buggyLendingLiskovProbe]
          [buggyLendingOverlayBackwardProbe]
          [buggyLendingCtiProbe] [buggyLendingGriefProbe] [buggyLendingAssumptionProbe]
          [buggyLendingInterleavingProbe] [buggyLendingMigrationProbe] [buggyLendingIsomorphicProbe]
          [buggyLendingNonInterferenceProbe] [buggyLendingReplayProbe] [buggyLendingEvolutionProbe])
        [lendingChallengeOverlay] defaultScheduleRegistry with
    | .ok rep =>
        !rep.overallPassed &&
        (rep.results.filter fun s => !s.verdict.isPassed).length == 11
    | .error _ => false
  let hardenedAccepted :=
    match runJsonPrototypeChain defaultPipeline
        (mkLendingTarget "hardened-lending"
          [hardenedLendingRoundingProbe, hardenedLendingLiskovProbe, hardenedLendingLivenessProbe]
          [hardenedLendingOverlayBackwardProbe]
          [hardenedLendingCtiProbe] [hardenedLendingGriefProbe] [hardenedLendingAssumptionProbe]
          [hardenedLendingInterleavingProbe] [hardenedLendingMigrationProbe] [hardenedLendingIsomorphicProbe]
          [hardenedLendingNonInterferenceProbe] [hardenedLendingReplayProbe] [hardenedLendingEvolutionProbe])
        [lendingChallengeOverlay] defaultScheduleRegistry with
    | .ok rep =>
        rep.overallPassed &&
        rep.results.any (fun s => s.name == "overlay-backward") &&
        rep.results.any (fun s => s.name == "design-challenge") &&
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

end VerticalPooSpec.Production.FinancialServices.LendingLiquidationFixture
