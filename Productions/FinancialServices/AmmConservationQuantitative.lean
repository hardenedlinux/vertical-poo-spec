/-
  SPDX-FileCopyrightText: 2026 hardenedlinux Linux Team and Contributors
  SPDX-License-Identifier: LGPL-2.1-or-later

  Dafny Hard-Cases Production Suite #2 (Financial Services):
  Native `rounding_law` / `reentrancy_law` Design-Challenge Probes,
  Stateful Fail-Closed Laws & Dynamic JSON-POO Scheduling.
-/

import LeanPoo.Evolution
import Productions.FinancialServices.AmmConservationCore

namespace VerticalPooSpec.Production.FinancialServices.AmmConservationFixture

open Lean (Json)
open LeanPoo.Business
open LeanPoo.Verification
open LeanPoo.Challenge

/-! ## 1. Stateful Fail-Closed AMM Transfer Law (`from == to` Aliasing-Safe) -/

def ammTransferStatefulStep (s : AmmState) (req : Bool × Bool × Nat) :
    AmmState × Except String AmmState :=
  let (fromA, toA, amt) := req
  let srcBal := if fromA then s.balA else s.balB
  if amt == 0 || amt > srcBal then
    (s, .error "amm-transfer-rejected-fail-closed")
  else if fromA == toA then
    (s, .ok s)
  else if fromA then
    let s' := { s with balA := s.balA - amt, balB := s.balB + amt }
    (s', .ok s')
  else
    let s' := { s with balB := s.balB - amt, balA := s.balA + amt }
    (s', .ok s')

def ammTransferStatefulFailClosedLaw :
    StatefulFailClosedLaw AmmState (Bool × Bool × Nat) String AmmState where
  name := "amm-transfer-aliasing-fail-closed"
  inv := fun s => ammInvariant s
  nominalDomain := fun s req =>
    let (fromA, _, amt) := req
    amt > 0 ∧ amt ≤ (if fromA then s.balA else s.balB)
  faultDomain := fun s req =>
    let (fromA, _, amt) := req
    amt = 0 ∨ amt > (if fromA then s.balA else s.balB)
  step := ammTransferStatefulStep
  witnessState := ammInitState
  witnessNominal := (true, true, 40)
  witnessFault := (true, false, 500)
  witnessState_inv := ⟨by decide, by decide, by decide⟩
  witnessNominal_ok := ⟨by decide, by decide⟩
  witnessFault_ok := Or.inr (by decide)
  fault_frames_and_errors := by
    intro s req _ hFault
    rcases req with ⟨fromA, toA, amt⟩
    unfold ammTransferStatefulStep
    dsimp only at hFault ⊢
    have hCond : ((amt == 0) || decide (amt > if fromA = true then s.balA else s.balB)) = true := by
      rcases hFault with hZero | hGt
      · simp [hZero]
      · simp [hGt]
    simp [hCond]
  nominal_preserves := by
    intro s req hInv hNom
    rcases req with ⟨fromA, toA, amt⟩
    rcases hInv with ⟨hPosY, hK, hSup⟩
    unfold ammTransferStatefulStep
    dsimp only at hNom ⊢
    rcases hNom with ⟨hPos, hLe⟩
    have hNe : (amt == 0) = false := by
      cases hA : amt with
      | zero => omega
      | succ _ => rfl
    have hCond : ((amt == 0) || decide (amt > if fromA = true then s.balA else s.balB)) = false := by
      simp [hNe, Nat.not_lt.mpr hLe]
    simp only [hCond, Bool.false_eq_true, ↓reduceIte]
    by_cases hAlias : (fromA == toA) = true
    · simp only [hAlias, ↓reduceIte]
      exact ⟨⟨hPosY, hK, hSup⟩, s, rfl⟩
    · simp only [hAlias, Bool.false_eq_true, ↓reduceIte]
      cases fromA with
      | true =>
          simp only [↓reduceIte] at hLe ⊢
          refine ⟨?_, _, rfl⟩
          dsimp only [ammInvariant]
          exact ⟨hPosY, hK, by omega⟩
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hLe ⊢
          refine ⟨?_, _, rfl⟩
          dsimp only [ammInvariant]
          exact ⟨hPosY, hK, by omega⟩

/-! ## 2. Multi-Step Auto-Seeding, `DesignChallengeProbe` & `OverlayBackwardProbe` -/

/-- Multi-step auto-seeded reachable prefixes (`Oracle.collectReachableSeeds`). -/
def ammBuggyAutoSeeds : List (AttackTrace AmmState AmmAction) :=
  Oracle.collectReachableSeeds ammIsInit [ammInitState] buggyAmmStep 1 16

def ammHardenedAutoSeeds : List (AttackTrace AmmState AmmAction) :=
  Oracle.collectReachableSeeds ammIsInit [ammInitState] hardenedAmmStep 1 16

def ammSeedTraces : List (AttackTrace AmmState AmmAction) :=
  ammBuggyAutoSeeds

private def ammBuggyFiniteStates : List AmmState :=
  (Oracle.collectReachableSeeds ammIsInit [ammInitState] buggyAmmStep 2 32).map AttackTrace.finalState

private def ammHardenedFiniteStates : List AmmState :=
  (Oracle.collectReachableSeeds ammIsInit [ammInitState] hardenedAmmStep 2 32).map AttackTrace.finalState ++
    [{ reserveX := 1, reserveY := 1, minK := 5000, userOutX := 0, balA := 100, balB := 100, totalSupply := 200 }]

private def ammThreatCatalog : List (ThreatGoal AmmState) :=
  [ { name := "reserve-x-low-watermark"
      isAttack := fun s => s.reserveX < 40
      severity := "medium" } ]

private def encodeAmmTrace (tr : AttackTrace AmmState AmmAction) : Json :=
  Json.mkObj
    [ ("stepCount", Lean.toJson tr.steps.length),
      ("reserveX", Lean.toJson tr.finalState.reserveX),
      ("reserveY", Lean.toJson tr.finalState.reserveY),
      ("supply", Lean.toJson (tr.finalState.balA + tr.finalState.balB)) ]

def buggyAmmOverlayBackwardProbe : OverlayBackwardProbe :=
  OverlayBackwardProbe.ofBusinessCatalog
    "amm-overlay-threat-catalog" ammBusinessSpec ammThreatCatalog
    (BackwardSystem.ofForwardStep ammIsInit ammBuggyFiniteStates buggyAmmStep)
    ammBuggyFiniteStates encodeAmmTrace

def hardenedAmmOverlayBackwardProbe : OverlayBackwardProbe :=
  OverlayBackwardProbe.ofBusinessCatalog
    "amm-overlay-threat-catalog" ammBusinessSpec ammThreatCatalog
    (BackwardSystem.ofForwardStep ammIsInit ammHardenedFiniteStates hardenedAmmStep)
    ammHardenedFiniteStates encodeAmmTrace

private def encodeAmmRoundingWit (w : Oracle.RoundingArbitrageWitness AmmState AmmAction) : Json :=
  Json.mkObj
    [ ("atomicOutX", Lean.toJson w.atomicNext.userOutX),
      ("splitOutX", Lean.toJson w.splitFinalState.userOutX) ]

private def encodeAmmAliasWit (w : Oracle.ReentrancyWitness AmmState AmmAction) : Json :=
  Json.mkObj
    [ ("finalSupply", Lean.toJson (w.finalState.balA + w.finalState.balB)),
      ("expectedSupply", Lean.toJson w.prefixTrace.finalState.totalSupply) ]

private def ammRoundingCands : List (AmmAction × List AmmAction) :=
  [(.swapYForX 10, [.swapYForX 5, .swapYForX 5])]

private def ammAliasSeqs : List (List AmmAction) :=
  [[.transfer true true 40]]

def buggyAmmRoundingProbe : Strengthening.DesignChallengeProbe :=
  Strengthening.DesignChallengeProbe.ofRoundingArbitrage
    "amm-swap-rounding-drainage" ammSwapRoundingLaw "buggy-amm"
    ammIsInit buggyAmmStep ammSeedTraces ammRoundingCands encodeAmmRoundingWit

def buggyAmmAliasingProbe : Strengthening.DesignChallengeProbe :=
  Strengthening.DesignChallengeProbe.ofReentrancyBypass
    "amm-self-transfer-aliasing" ammSelfTransferAliasingLaw "buggy-amm"
    ammIsInit buggyAmmStep ammSeedTraces ammAliasSeqs encodeAmmAliasWit

def hardenedAmmRoundingProbe : Strengthening.DesignChallengeProbe :=
  Strengthening.DesignChallengeProbe.ofRoundingArbitrage
    "amm-swap-rounding-drainage" ammSwapRoundingLaw "hardened-amm"
    ammIsInit hardenedAmmStep ammHardenedAutoSeeds ammRoundingCands encodeAmmRoundingWit

def hardenedAmmAliasingProbe : Strengthening.DesignChallengeProbe :=
  Strengthening.DesignChallengeProbe.ofReentrancyBypass
    "amm-self-transfer-aliasing" ammSelfTransferAliasingLaw "hardened-amm"
    ammIsInit hardenedAmmStep ammHardenedAutoSeeds ammAliasSeqs encodeAmmAliasWit

def hardenedAmmLivenessProbe : Strengthening.DesignChallengeProbe :=
  Strengthening.DesignChallengeProbe.ofWorkflowLiveness
    "amm-legitimate-trade" ammBusinessSpec "hardened-amm"
    ammIsInit hardenedAmmStep [ammInitState] ammLegitimateTradeGoal

/-! ## 3. Kernel-Proved Disproof & Liveness Theorems (`0 sorryAx`, `0 native_decide`) -/

theorem buggy_amm_rounding_arbitrage_disproved :
    ∃ w : Oracle.RoundingArbitrageWitness AmmState AmmAction,
      Oracle.verifyRoundingArbitrage ammSwapRoundingLaw
        (CheckedSystem.ofForwardStep "buggy-amm" ammIsInit buggyAmmStep) w = true :=
  Strengthening.DesignChallengeProbe.ofRoundingArbitrage_refuted_disproves
    "amm-swap-rounding-drainage" ammSwapRoundingLaw "buggy-amm"
    ammIsInit buggyAmmStep ammSeedTraces ammRoundingCands encodeAmmRoundingWit {} _ _ _ rfl

theorem buggy_amm_self_transfer_inflation_disproved :
    ∃ w : Oracle.ReentrancyWitness AmmState AmmAction,
      Oracle.verifyReentrancyBypass ammSelfTransferAliasingLaw
        (CheckedSystem.ofForwardStep "buggy-amm" ammIsInit buggyAmmStep) w = true :=
  Strengthening.DesignChallengeProbe.ofReentrancyBypass_refuted_disproves
    "amm-self-transfer-aliasing" ammSelfTransferAliasingLaw "buggy-amm"
    ammIsInit buggyAmmStep ammSeedTraces ammAliasSeqs encodeAmmAliasWit {} _ _ _ rfl

theorem hardened_amm_liveness_certified :
    ∃ s, Reachable ammIsInit (fun s a s' => (a, s') ∈ hardenedAmmStep s) s ∧
      ammBusinessSpec.anyThreatActive s = false ∧
      ammLegitimateTradeGoal.isReached s = true :=
  Strengthening.DesignChallengeProbe.ofWorkflowLiveness_survived_certifies
    "amm-legitimate-trade" ammBusinessSpec "hardened-amm"
    ammIsInit hardenedAmmStep [ammInitState] ammLegitimateTradeGoal {} _ _ rfl

/-! ## 4. Higher-Dimension Probes (`inductive-gap`, `griefing-liveness`, `assumption-stress`) -/

private def ammConservationBoolInv (s : AmmState) : Bool :=
  decide (s.minK ≤ s.reserveX * s.reserveY) && (s.balA + s.balB == s.totalSupply)

private def encodeAmmState (s : AmmState) : Json :=
  Json.mkObj
    [ ("reserveX", Lean.toJson s.reserveX),
      ("reserveY", Lean.toJson s.reserveY),
      ("balA", Lean.toJson s.balA),
      ("balB", Lean.toJson s.balB),
      ("totalSupply", Lean.toJson s.totalSupply) ]

private def encodeAmmAction : AmmAction → Json
  | .swapYForX dy => Json.mkObj [("op", .str "swapYForX"), ("dy", Lean.toJson dy)]
  | .transfer f t a => Json.mkObj [("op", .str "transfer"), ("fromA", .bool f), ("toA", .bool t), ("amt", Lean.toJson a)]

private def buggyAmmCheckedSys : CheckedSystem AmmState AmmAction :=
  CheckedSystem.ofForwardStep "buggy-amm" ammIsInit buggyAmmStep

private def hardenedAmmCheckedSys : CheckedSystem AmmState AmmAction :=
  CheckedSystem.ofForwardStep "hardened-amm" ammIsInit hardenedAmmStep

private def buggyAmmCti? : Option (Inductive.CtiWitness AmmState AmmAction) :=
  Inductive.searchCti buggyAmmCheckedSys ammConservationBoolInv ammBuggyFiniteStates buggyAmmStep

/-- **Kernel CTI Disproof (`0 sorryAx`)**: `ammConservationBoolInv` is NOT
inductive on `buggyAmmStep` (self-transfer aliasing / ceil-swap breaks `k`). -/
theorem buggy_amm_cti_disproved :
    ¬ (∀ s a s', ammConservationBoolInv s = true → buggyAmmCheckedSys.stepRel s a s' → ammConservationBoolInv s' = true) := by
  cases h : buggyAmmCti? with
  | some w =>
      exact Inductive.verifyCti_disproves_inductiveness buggyAmmCheckedSys ammConservationBoolInv w
        (Inductive.searchCti_sound buggyAmmCheckedSys ammConservationBoolInv ammBuggyFiniteStates buggyAmmStep w h)
  | none =>
      have hSome : buggyAmmCti?.isSome = true := by decide
      rw [h] at hSome; cases hSome

private def ammAliasTrace : AttackTrace AmmState AmmAction :=
  { initial := ammInitState
    steps := [(.transfer true true 40, { ammInitState with balA := 140 })] }

/-- **Kernel Assumption-Drop Collapse (`0 sorryAx`)**: dropping the
`"distinct-transfer-accounts"` assumption collapses supply conservation on `buggyAmmCheckedSys`. -/
theorem buggy_amm_assumption_collapse_disproved :
    ¬ (∀ s, Reachable buggyAmmCheckedSys.isInit buggyAmmCheckedSys.stepRel s →
        ammBusinessSpec.anyThreatActive s = false) :=
  Inductive.assumptionStress_ofCheckedDrop_disproves_dropped_safety
    "amm-self-transfer-aliasing" "distinct-transfer-accounts" false
    ammBusinessSpec buggyAmmCheckedSys ammAliasTrace encodeAmmState encodeAmmAction (by decide)

def buggyAmmCtiProbe : Inductive.CtiProbe :=
  Inductive.CtiProbe.ofForwardStep "amm-buggy-cti" ammIsInit ammConservationBoolInv
    ammBuggyFiniteStates buggyAmmStep encodeAmmState encodeAmmAction

def hardenedAmmCtiProbe : Inductive.CtiProbe :=
  Inductive.CtiProbe.ofForwardStep "amm-hardened-cti" ammIsInit ammConservationBoolInv
    ammHardenedFiniteStates hardenedAmmStep encodeAmmState encodeAmmAction

def hardenedAmmGriefProbe : Inductive.GriefingProbe :=
  Inductive.GriefingProbe.ofForwardStep "amm-hardened-anti-grief" ammIsInit
    hardenedAmmStep hardenedAmmStep [ammInitState]
    (fun s => s.userOutX > 0 && ammConservationBoolInv s) encodeAmmState encodeAmmAction

def buggyAmmAssumptionProbe : Inductive.AssumptionStressProbe :=
  Inductive.AssumptionStressProbe.ofCheckedDrop "amm-self-transfer-aliasing" "distinct-transfer-accounts"
    false ammBusinessSpec buggyAmmCheckedSys ammAliasTrace encodeAmmState encodeAmmAction

def hardenedAmmAssumptionProbe : Inductive.AssumptionStressProbe :=
  Inductive.AssumptionStressProbe.ofCheckedDrop "amm-hardened-aliasing-guard" "distinct-transfer-accounts"
    true ammBusinessSpec hardenedAmmCheckedSys ammAliasTrace encodeAmmState encodeAmmAction

/-! ## 4b. Order-Dependence (`interleaving-schedule`) & State-Migration (`state-migration`) Probes -/

private def buggyAmmOrderStep (s : AmmState) : List (AmmAction × AmmState) :=
  let out := if s.balA > 100 then 5 else 2
  [ (.swapYForX 20, { s with reserveY := s.reserveY + 20, userOutX := s.userOutX + out }),
    (.transfer true true 40, { s with balA := s.balA + 40 }) ]

private def hardenedAmmOrderStep (s : AmmState) : List (AmmAction × AmmState) :=
  [ (.swapYForX 20, { s with reserveY := s.reserveY + 20, userOutX := s.userOutX + 2 }),
    (.transfer true false 40, { s with balA := s.balA - 40, balB := s.balB + 40 }) ]

private def ammOrderSafe (s1 s2 : AmmState) : Bool :=
  s1.userOutX == s2.userOutX && (s1.balA + s1.balB == s1.totalSupply) &&
    (s2.balA + s2.balB == s2.totalSupply)

private def buggyAmmInterleaving? : Option (Relational.InterleavingWitness AmmState AmmAction) :=
  Relational.searchInterleavingDivergence buggyAmmOrderStep ammOrderSafe
    [ammInitState] [(.swapYForX 20, .transfer true true 40)]

/-- **Kernel Interleaving Disproof (`0 sorryAx`)**: reordering an unguarded
self-transfer ahead of a swap diverges AMM swap execution & supply conservation. -/
theorem buggy_amm_mev_interleaving_disproved :
    ¬ (∀ s a1 a2 m1 e1 m2 e2,
        (a1, m1) ∈ buggyAmmOrderStep s → (a2, e1) ∈ buggyAmmOrderStep m1 →
        (a2, m2) ∈ buggyAmmOrderStep s → (a1, e2) ∈ buggyAmmOrderStep m2 →
        ammOrderSafe e1 e2 = true) := by
  cases h : buggyAmmInterleaving? with
  | some w =>
      refine Relational.verifyInterleavingDivergence_disproves_commutativity
        (fun s a s' => (a, s') ∈ buggyAmmOrderStep s)
        (fun s a s' => (buggyAmmOrderStep s).any fun p => p.1 == a && p.2 == s')
        (fun s a s' hChk => by
          obtain ⟨⟨a0, s0⟩, hMem, hEq⟩ := List.any_eq_true.mp hChk
          simp only [Bool.and_eq_true, beq_iff_eq] at hEq
          rcases hEq with ⟨rfl, rfl⟩; exact hMem)
        ammOrderSafe w
        (Relational.searchInterleavingDivergence_sound buggyAmmOrderStep ammOrderSafe
          [ammInitState] [(.swapYForX 20, .transfer true true 40)] w h)
  | none =>
      have hSome : buggyAmmInterleaving?.isSome = true := by decide
      rw [h] at hSome; cases hSome

private def buggyAmmV2Migrate (s : AmmState) : AmmState :=
  { s with minK := s.minK + 1000 }

private def hardenedAmmV2Migrate (s : AmmState) : AmmState :=
  { s with minK := min s.minK (s.reserveX * s.reserveY) }

private def buggyAmmMigration? : Option (Relational.StateMigrationWitness AmmState AmmState) :=
  Relational.searchMigrationBreakage ammConservationBoolInv buggyAmmV2Migrate ammConservationBoolInv
    [ammInitState]

/-- **Kernel State-Migration Disproof (`0 sorryAx`)**: raising `minK` blindly
during v1→v2 pool migration breaks `k`-conservation on valid v1 states. -/
theorem buggy_amm_migration_breakage_disproved :
    ¬ (∀ s : AmmState, ammConservationBoolInv s = true →
        ammConservationBoolInv (buggyAmmV2Migrate s) = true) := by
  cases h : buggyAmmMigration? with
  | some w =>
      exact Relational.verifyMigrationBreakage_disproves_preservation
        ammConservationBoolInv buggyAmmV2Migrate ammConservationBoolInv w
        (Relational.searchMigrationBreakage_sound ammConservationBoolInv buggyAmmV2Migrate ammConservationBoolInv
          [ammInitState] w h)
  | none =>
      have hSome : buggyAmmMigration?.isSome = true := by decide
      rw [h] at hSome; cases hSome

def buggyAmmInterleavingProbe : Relational.InterleavingProbe :=
  Relational.InterleavingProbe.ofForwardStep "amm-mev-swap-transfer-reorder" buggyAmmOrderStep ammOrderSafe
    [ammInitState] [(.swapYForX 20, .transfer true true 40)] encodeAmmState encodeAmmAction

def hardenedAmmInterleavingProbe : Relational.InterleavingProbe :=
  Relational.InterleavingProbe.ofForwardStep "amm-hardened-swap-transfer-commute" hardenedAmmOrderStep ammOrderSafe
    [ammInitState] [(.swapYForX 20, .transfer true false 40)] encodeAmmState encodeAmmAction

def buggyAmmMigrationProbe : Relational.StateMigrationProbe :=
  Relational.StateMigrationProbe.ofMigration "amm-v1-to-v2-minK-breakage"
    ammConservationBoolInv buggyAmmV2Migrate ammConservationBoolInv
    [ammInitState] encodeAmmState encodeAmmState

def hardenedAmmMigrationProbe : Relational.StateMigrationProbe :=
  Relational.StateMigrationProbe.ofMigration "amm-v1-to-v2-safe-migration"
    ammConservationBoolInv hardenedAmmV2Migrate ammConservationBoolInv
    ammHardenedFiniteStates encodeAmmState encodeAmmState

/-! ## 4c. `isomorphic-perturbation` Unit-Scale Equivariance Refutation -/

private def ammScaleValid (p : Nat × Nat) : Bool := decide (p.1 > 0 && p.2 > 0)
private def ammScaleIso (p : Nat × Nat) : Nat × Nat := (p.1 * 10, p.2 * 10)
private def buggyAmmHardcodedSwapCap (p : Nat × Nat) : Bool :=
  decide (p.2 ≤ p.1 && p.2 ≤ 100)
private def hardenedAmmScaleInvariant (p : Nat × Nat) : Bool :=
  decide (p.2 ≤ p.1)
private def ammScaleSeeds : List (Nat × Nat) := [(100, 50), (200, 100), (50, 80)]
private def encodeAmmScalePair (p : Nat × Nat) : Json :=
  Json.mkObj [("reserveY", Lean.toJson p.1), ("swapIn", Lean.toJson p.2)]

/-- **Kernel Isomorphic-Perturbation Disproof (`0 sorryAx`)**: hardcoding a
literal swap-size ceiling (`dy ≤ 100`) breaks decimal unit-scale equivariance. -/
theorem buggy_amm_isomorphic_scale_disproved :
    ¬ (∀ x, ammScaleValid x = true →
        (buggyAmmHardcodedSwapCap (ammScaleIso x) == buggyAmmHardcodedSwapCap x) = true) := by
  cases h : Relational.searchIsomorphicBreakage ammScaleValid buggyAmmHardcodedSwapCap ammScaleIso id (· == ·) ammScaleSeeds with
  | some w =>
      exact Relational.verifyIsomorphicBreakage_disproves_equivariance
        ammScaleValid buggyAmmHardcodedSwapCap ammScaleIso id (· == ·) w
        (Relational.searchIsomorphicBreakage_sound ammScaleValid buggyAmmHardcodedSwapCap ammScaleIso id (· == ·) ammScaleSeeds w h)
  | none =>
      have hSome : (Relational.searchIsomorphicBreakage ammScaleValid buggyAmmHardcodedSwapCap ammScaleIso id (· == ·) ammScaleSeeds).isSome = true := by decide
      rw [h] at hSome; cases hSome

def buggyAmmIsomorphicProbe : Relational.IsomorphicProbe :=
  Relational.IsomorphicProbe.ofEquivariance "amm-hardcoded-swap-cap-scale-breakage"
    ammScaleValid buggyAmmHardcodedSwapCap ammScaleIso id (· == ·) ammScaleSeeds encodeAmmScalePair Json.bool

def hardenedAmmIsomorphicProbe : Relational.IsomorphicProbe :=
  Relational.IsomorphicProbe.ofEquivariance "amm-hardened-unit-scale-equivariance"
    ammScaleValid hardenedAmmScaleInvariant ammScaleIso id (· == ·) ammScaleSeeds encodeAmmScalePair Json.bool

/-! ## 5. Dynamic JSON-POO Adversarial Refutation Pipeline -/

def ammDesignChallengeOverlay : Json :=
  Json.mkObj
    [ ("pipelineName", .str "financial-services.amm-conservation.adversarial"),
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
      ("tags+", .arr #[.str "dafny-hard-cases", .str "nonlinear-amm-zero-smt", .str "adversarial-refutation", .str "hyperproperty-non-interference", .str "differential-witness-replay", .str "kernel-guarded-rsi"]),
      ("params", Json.mkObj
        [ ("overlayBackward", Json.mkObj
            [ ("minDepth", .num 14),
              ("minExpanded", .num 512),
              ("extraThreats", .arr #[.str "reserve-x-low-watermark"]),
              ("escalateToQuint", .bool true) ]) ]) ]

private def ammNiLowEq (a b : Nat × Nat) : Bool := a.1 == b.1
private def buggyAmmMempoolLeakQuote (p : Nat × Nat) : Nat := p.1 + p.2
private def hardenedAmmIsolatedQuote (p : Nat × Nat) : Nat := p.1
private def ammNiPairs : List ((Nat × Nat) × (Nat × Nat)) := [((100, 0), (100, 50)), ((200, 10), (200, 90))]

/-- Kernel 2-safety disproof: conditioning an AMM quote on an unrelated secret
pending mempool order (`p.2`) breaks non-interference. -/
theorem buggy_amm_mempool_nonInterference_disproved :
    ¬ (∀ i1 i2, ammNiLowEq i1 i2 = true →
        (buggyAmmMempoolLeakQuote (id i1) == buggyAmmMempoolLeakQuote (id i2)) = true) := by
  cases h : Hyperproperty.searchBreakage ammNiLowEq id buggyAmmMempoolLeakQuote (· == ·) ammNiPairs with
  | some w =>
      exact Hyperproperty.verifyBreakage_disproves_nonInterference
        ammNiLowEq id buggyAmmMempoolLeakQuote (· == ·) w
        (Hyperproperty.searchBreakage_sound ammNiLowEq id buggyAmmMempoolLeakQuote (· == ·) ammNiPairs w h)
  | none =>
      have hSome : (Hyperproperty.searchBreakage ammNiLowEq id buggyAmmMempoolLeakQuote (· == ·) ammNiPairs).isSome = true := by decide
      rw [h] at hSome; cases hSome

private def encAmmNiIn (p : Nat × Nat) : Json :=
  Json.mkObj [("publicSwap", Lean.toJson p.1), ("secretMempool", Lean.toJson p.2)]

def buggyAmmNonInterferenceProbe : Hyperproperty.NonInterferenceProbe :=
  Hyperproperty.NonInterferenceProbe.ofStepPair "amm-mempool-frontrun-leak"
    ammNiLowEq id buggyAmmMempoolLeakQuote (· == ·) ammNiPairs encAmmNiIn Lean.toJson

def hardenedAmmNonInterferenceProbe : Hyperproperty.NonInterferenceProbe :=
  Hyperproperty.NonInterferenceProbe.ofStepPair "amm-isolated-quote-non-interference"
    ammNiLowEq id hardenedAmmIsolatedQuote (· == ·) ammNiPairs encAmmNiIn Lean.toJson

private def buggyAmmHostSwapCheck (p : Nat × Nat) : Bool :=
  if p == (50, 80) then false else decide (p.2 ≤ p.1 || p.2 == 150)

private def ammReplayHeldOutCases : List ((Nat × Nat) × Bool) :=
  [((100, 50), true), ((100, 150), true), ((50, 80), true)]

/-- Kernel differential replay disproof: an AMM host contract blocking one
overflow PoV `(50, 80)` while accepting `(100, 150)` disproves refinement. -/
theorem buggy_amm_host_replay_disproved :
    ¬ (∀ x, ammScaleValid x = true →
        (buggyAmmHostSwapCheck x == hardenedAmmScaleInvariant x) = true) := by
  let w : Replay.DifferentialWitness (Nat × Nat) Bool :=
    { input := (100, 150), expectedOut := false, hostOut := true }
  exact Replay.verifyDivergence_disproves_refinement
    ammScaleValid hardenedAmmScaleInvariant buggyAmmHostSwapCheck (· == ·) w rfl (by decide)

def buggyAmmReplayProbe : Replay.ReplayProbe :=
  Replay.ReplayProbe.ofHostFn "amm-host-incomplete-swap-patch"
    ammScaleValid hardenedAmmScaleInvariant buggyAmmHostSwapCheck (· == ·) 2
    ammReplayHeldOutCases encodeAmmScalePair Json.bool

def hardenedAmmReplayProbe : Replay.ReplayProbe :=
  Replay.ReplayProbe.ofHostFn "amm-host-differential-replay"
    ammScaleValid hardenedAmmScaleInvariant hardenedAmmScaleInvariant (· == ·) 2
    ammReplayHeldOutCases encodeAmmScalePair Json.bool

private def ammKernelDigest : String := "sha256:vps-amm-kernel-v1"
private def ammFloorGen0 : LeanPoo.Evolution.GenerationFloor :=
  { minDepth := 6, minExpanded := 256, minHeldOut := 2, requiredPrototypes := ["witness-replay"] }
private def ammFloorGen1 : LeanPoo.Evolution.GenerationFloor :=
  { minDepth := 14, minExpanded := 512, minHeldOut := 3,
    requiredPrototypes := ["witness-replay", "monotonic-evolution"] }

private def hardenedAmmEvolutionStep : LeanPoo.Evolution.EvolutionStep :=
  { generation := 1
    boundary := { kernelDigestBefore := ammKernelDigest, kernelDigestAfter := ammKernelDigest }
    floorBefore := ammFloorGen0
    floorAfter := ammFloorGen1
    priorArchive := [{ defectId := "amm-ceil-drainage", kernelCertified := true, eliminatedAfter := true }]
    newlyDiscovered := [{ defectId := "amm-replay-dust-6-2", kernelCertified := true, eliminatedAfter := true }]
    newlyRepairedCount := 1 }

private def buggyAmmTamperedStep : LeanPoo.Evolution.EvolutionStep :=
  { hardenedAmmEvolutionStep with
    boundary := { kernelDigestBefore := ammKernelDigest, kernelDigestAfter := "sha256:amm-tampered" } }

/-- Kernel RSI immutability disproof: tampering with the AMM verification kernel
digest is rejected as `.kernelTampered` and blocked from `EvolutionGraph` admission. -/
theorem buggy_amm_evolution_tamper_disproved :
    LeanPoo.Evolution.adjudicateEvolution buggyAmmTamperedStep = .kernelTampered ∧
    ∀ g' : LeanPoo.Evolution.EvolutionGraph,
      ({ rootId := "amm-gen-0"
         nodes := [{ nodeId := "amm-gen-0", kernelDigest := ammKernelDigest, floor := ammFloorGen0 }]
         edges := [] } : LeanPoo.Evolution.EvolutionGraph).admitEdge
        { nodeId := "amm-gen-1", parentId? := some "amm-gen-0", generation := 1,
          kernelDigest := "sha256:amm-tampered", floor := ammFloorGen1 }
        { fromId := "amm-gen-0", toId := "amm-gen-1", step := buggyAmmTamperedStep } ≠ .admitted g' := by
  have hTamper : LeanPoo.Evolution.adjudicateEvolution buggyAmmTamperedStep = .kernelTampered :=
    LeanPoo.Evolution.adjudicateEvolution_rejects_kernel_tampering _ rfl
  refine ⟨hTamper, LeanPoo.Evolution.admitEdge_rejects_non_improved _ _ _ ?_⟩
  rw [hTamper]; intro h; cases h

def buggyAmmEvolutionProbe : LeanPoo.Evolution.EvolutionProbe :=
  LeanPoo.Evolution.EvolutionProbe.ofStep "amm-tampered-rsi-step" buggyAmmTamperedStep

def hardenedAmmEvolutionProbe : LeanPoo.Evolution.EvolutionProbe :=
  LeanPoo.Evolution.EvolutionProbe.ofStep "amm-monotonic-rsi-ratchet" hardenedAmmEvolutionStep

private def mkAmmTarget (name : String)
    (probes : List Strengthening.DesignChallengeProbe)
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
    positiveWitnesses := [("self-transfer-safe", (ammTransferStatefulStep ammInitState (true, true, 40)).2.isOk)]
    backwardProbes := [BackwardProbe.ofOptionSearch "clean-amm-backward" (fun _ _ => none)]
    overlayBackwardProbes := oProbes
    mutants :=
      [ { name := "amm-ceil-rounding-mutant", mandatory := true, killed := true },
        { name := "amm-self-transfer-aliasing-mutant", mandatory := true, killed := true } ]
    designChallenges := probes
    ctiProbes := ctiPs
    griefingProbes := griefPs
    assumptionStressProbes := asmPs
    interleavingProbes := interPs
    migrationProbes := migPs
    isomorphicProbes := isoPs
    nonInterferenceProbes := niPs
    replayProbes := repPs
    evolutionProbes := evoPs }

def ammPipelineAuditOk : Bool :=
  let buggyRejected :=
    match runJsonPrototypeChain defaultPipeline
        (mkAmmTarget "buggy-amm"
          [buggyAmmRoundingProbe, buggyAmmAliasingProbe] [buggyAmmOverlayBackwardProbe]
          [buggyAmmCtiProbe] [hardenedAmmGriefProbe] [buggyAmmAssumptionProbe]
          [buggyAmmInterleavingProbe] [buggyAmmMigrationProbe] [buggyAmmIsomorphicProbe]
          [buggyAmmNonInterferenceProbe] [buggyAmmReplayProbe] [buggyAmmEvolutionProbe])
        [ammDesignChallengeOverlay] defaultScheduleRegistry with
    | .ok rep =>
        !rep.overallPassed &&
        (rep.results.filter fun s => !s.verdict.isPassed).length == 10
    | .error _ => false
  let hardenedAccepted :=
    match runJsonPrototypeChain defaultPipeline
        (mkAmmTarget "hardened-amm"
          [hardenedAmmRoundingProbe, hardenedAmmAliasingProbe, hardenedAmmLivenessProbe]
          [hardenedAmmOverlayBackwardProbe]
          [hardenedAmmCtiProbe] [hardenedAmmGriefProbe] [hardenedAmmAssumptionProbe]
          [hardenedAmmInterleavingProbe] [hardenedAmmMigrationProbe] [hardenedAmmIsomorphicProbe]
          [hardenedAmmNonInterferenceProbe] [hardenedAmmReplayProbe] [hardenedAmmEvolutionProbe])
        [ammDesignChallengeOverlay] defaultScheduleRegistry with
    | .ok rep =>
        rep.overallPassed &&
        rep.results.any (fun s => s.name == "design-challenge") &&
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

end VerticalPooSpec.Production.FinancialServices.AmmConservationFixture
