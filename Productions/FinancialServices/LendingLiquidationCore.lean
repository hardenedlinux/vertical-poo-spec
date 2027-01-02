/-
  SPDX-FileCopyrightText: 2026 hardenedlinux Linux Team and Contributors
  SPDX-License-Identifier: LGPL-2.1-or-later

  Dafny Hard-Cases Production Suite #3 (Financial Services):
  Collateralized Lending Liquidation, Interest-Accrual Precision & Liskov
  Trait-Weakening (`Productions/FinancialServices/LendingLiquidationCore.lean`).

  Reproduces two empirical Dafny/Z3 pain points:
  1. `dafny#1248` / `#4760` nonlinear interest-accrual rounding dust: floor-
     rounded origination interest lets split micro-borrows (`[10, 10]`) pay `0`
     interest vs `1` on an atomic `20` borrow, whereas ceil-rounded interest is
     proved unboundedly sub-additive (`0 Z3`, `0 sorryAx`).
  2. `dafny#5840` / `#1588` Liskov trait precondition weakening: a relaxed
     liquidation override omits the strict under-collateralization guard
     (`collateral * 100 < debt * 150`), seizing healthy vaults after
     `deposit → borrow`.
-/

import LeanPoo

namespace VerticalPooSpec.Production.FinancialServices.LendingLiquidationFixture

open LeanPoo.Business
open LeanPoo.Business.Syntax
open LeanPoo.Verification

/-! ## 1. Lending Vault State & Actions -/

structure LendingState where
  collateral : Nat
  debt : Nat
  accruedInterest : Nat
  healthySeized : Bool
  deriving DecidableEq, Repr

inductive LendingAction where
  | deposit (amt : Nat)
  | borrow (amt : Nat)
  | liquidate
  deriving DecidableEq, Repr

def lendingInitState : LendingState :=
  { collateral := 0
    debt := 0
    accruedInterest := 0
    healthySeized := false }

def lendingIsInit (s : LendingState) : Bool := s == lendingInitState

/-! ## 2. Unbounded Zero-SMT Interest-Accrual Sub-Additivity -/

/-- Buggy floor-rounded origination interest (5%): rounds small borrows to 0. -/
def buggyOriginationInterest (amt : Nat) : Nat :=
  (amt * 5) / 100

/-- Hardened ceiling-rounded origination interest (5%): rounds UP against the
borrower so split micro-borrows can NEVER undercut atomic interest. -/
def hardenedOriginationInterest (amt : Nat) : Nat :=
  (amt * 5 + 99) / 100

/-- Constructive zero-interest split-borrow refutation: `[10, 10]` pays `0 + 0 = 0 < 1`. -/
theorem buggy_lending_split_borrow_zero_interest :
    buggyOriginationInterest 10 + buggyOriginationInterest 10 < buggyOriginationInterest 20 := by
  decide

/-- **Unbounded Ceiling-Interest Sub-Additivity (0 Z3 / 0 SMT)**: for ALL
unbounded `a b : Nat`, splitting a borrow `a + b` under `hardenedOriginationInterest`
NEVER yields strictly lower interest than an atomic borrow. -/
theorem hardened_interest_subadditive_unbounded (a b : Nat) :
    hardenedOriginationInterest (a + b) ≤
      hardenedOriginationInterest a + hardenedOriginationInterest b := by
  unfold hardenedOriginationInterest
  rw [Nat.add_mul]
  omega

/-! ## 3. Buggy (Floor-Dust + Liskov Weakened Liquidation) vs Hardened Vaults -/

/-- Over-collateralization invariant (150% minimum ratio) & zero premature seizures. -/
def lendingInvariant (s : LendingState) : Prop :=
  s.debt * 150 ≤ s.collateral * 100 ∧ s.healthySeized = false

/-- Buggy lending vault reproducing:
1. Floor-rounded `buggyOriginationInterest` (zero-interest split borrows once funded);
2. Liskov-weakened `liquidate` allowing seizure whenever `debt > 0` even when
   the vault is strictly healthy (`debt * 150 ≤ collateral * 100`). -/
def buggyLendingStep (s : LendingState) : List (LendingAction × LendingState) :=
  let depActs :=
    if s.collateral == 0 then
      [(.deposit 300, { s with collateral := s.collateral + 300 })]
    else []
  let borrowActs :=
    if s.collateral ≥ 300 && s.debt ≤ 20 then
      [20, 10].filterMap fun amt =>
        let fee := buggyOriginationInterest amt
        let newDebt := s.debt + amt + fee
        if newDebt * 150 ≤ s.collateral * 100 then
          some (.borrow amt, { s with debt := newDebt, accruedInterest := s.accruedInterest + fee })
        else none
    else []
  let liqActs :=
    if s.debt > 0 && !s.healthySeized then
      -- Liskov precondition weakening: omits `s.collateral * 100 < s.debt * 150`!
      let wasHealthy := s.debt * 150 ≤ s.collateral * 100
      [(.liquidate, { s with collateral := 0, debt := 0, healthySeized := s.healthySeized || wasHealthy })]
    else []
  depActs ++ borrowActs ++ liqActs

/-- Hardened lending vault:
1. Ceil-rounded `hardenedOriginationInterest` eliminating zero-interest dust;
2. Strict health-factor liquidation guard `s.collateral * 100 < s.debt * 150`. -/
def hardenedLendingStep (s : LendingState) : List (LendingAction × LendingState) :=
  let depActs :=
    if s.collateral == 0 then
      [(.deposit 300, { s with collateral := s.collateral + 300 })]
    else []
  let borrowActs :=
    if s.collateral ≥ 300 && s.debt ≤ 20 then
      [20, 10].filterMap fun amt =>
        let fee := hardenedOriginationInterest amt
        let newDebt := s.debt + amt + fee
        if newDebt * 150 ≤ s.collateral * 100 then
          some (.borrow amt, { s with debt := newDebt, accruedInterest := s.accruedInterest + fee })
        else none
    else []
  let liqActs :=
    if s.debt > 0 && s.collateral * 100 < s.debt * 150 then
      [(.liquidate, { s with collateral := 0, debt := 0 })]
    else []
  depActs ++ borrowActs ++ liqActs

/-! ## 4. Unbounded Inductive Collateralization & Solvency Proof (`0 sorryAx`) -/

theorem hardenedLendingStep_preserves_invariant (s s' : LendingState) (a : LendingAction)
    (hInv : lendingInvariant s)
    (hStep : (a, s') ∈ hardenedLendingStep s) :
    lendingInvariant s' := by
  rcases hInv with ⟨hCol, hSeiz⟩
  unfold hardenedLendingStep at hStep
  simp only [List.mem_append, List.mem_filterMap, List.mem_cons, List.not_mem_nil, or_false] at hStep
  rcases hStep with ((hDep | hBor) | hLiq)
  · split at hDep
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hDep
      rcases hDep with ⟨_, rfl⟩
      dsimp only [lendingInvariant]
      exact ⟨by omega, hSeiz⟩
    · simp at hDep
  · split at hBor
    · simp only [List.mem_filterMap] at hBor
      rcases hBor with ⟨amt, _, hOpt⟩
      split at hOpt
      · rename_i hGuard
        simp only [Option.some.injEq, Prod.mk.injEq] at hOpt
        rcases hOpt with ⟨_, rfl⟩
        exact ⟨hGuard, hSeiz⟩
      · cases hOpt
    · simp at hBor
  · split at hLiq
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hLiq
      rcases hLiq with ⟨_, rfl⟩
      dsimp only [lendingInvariant]
      exact ⟨by decide, hSeiz⟩
    · simp at hLiq

/-- **Unbounded Multi-Step Lending Solvency Theorem**: across ANY finite
sequence of deposits, borrows, and liquidations, `hardenedLendingStep`
preserves 150% over-collateralization and never seizes a healthy vault. -/
theorem hardenedLending_reachable_preserves_invariant :
    ∀ s, Reachable lendingIsInit (fun s a s' => (a, s') ∈ hardenedLendingStep s) s →
      lendingInvariant s := by
  intro s hReach
  induction hReach with
  | init hInit =>
      have hEq : _ = lendingInitState := eq_of_beq hInit
      rw [hEq]
      exact ⟨by decide, rfl⟩
  | step _ hStep ih =>
      exact hardenedLendingStep_preserves_invariant _ _ _ ih hStep

/-! ## 5. Declarative `LeanPoo.Business` Spec, Threat Catalog & Native Laws -/

def lendingBusinessSpec : BusinessSpec LendingState LendingAction where
  name := "financial-lending-liquidation-spec"
  protocol :=
    { inv := lendingInvariant
      authorized := fun s a => ∃ s', (a, s') ∈ hardenedLendingStep s
      transition := fun s a s' => (a, s') ∈ hardenedLendingStep s
      step_sound := fun s a s' hInv _ hStep =>
        hardenedLendingStep_preserves_invariant s s' a hInv hStep }
  threats :=
    [ { name := "undercollateralized-vault"
        isAttack := fun s => s.debt * 150 > s.collateral * 100
        severity := "critical" } ]
  assumptions := ["collateral-oracle-bounded"]
  guarantees := ["overcollateralized-150pct-unbounded", "ceil-interest-subadditive-unbounded"]

/-- Extensible `$appendOnly` threat catalog activated dynamically by
`"overlay-backward"` JSON-POO overlays (`extraThreats: ["healthy-vault-seized"]`). -/
def lendingThreatCatalog : List (ThreatGoal LendingState) :=
  [ { name := "healthy-vault-seized"
      isAttack := fun s => s.healthySeized
      severity := "critical" },
    { name := "zero-interest-active-debt"
      isAttack := fun s => s.debt > 0 && s.accruedInterest == 0
      severity := "high" } ]

/-- Native `rounding_law`: splitting a borrow MUST NOT yield strictly lower
accrued origination interest (`direction: lower`). -/
def lendingInterestRoundingLaw : RoundingArbitrageLaw LendingState LendingAction :=
  rounding_law "lending-split-borrow-zero-interest" (s : LendingState)
    metric: s.accruedInterest
    direction: lower
    severity: "high"

/-- Native `reentrancy_law`: liquidation interaction MUST NOT seize a healthy vault. -/
def lendingLiquidationLiskovLaw : ReentrancyInteractionLaw LendingState LendingAction :=
  reentrancy_law "lending-liskov-weakened-liquidation" (a : LendingAction) (_s0 : LendingState) (s1 : LendingState)
    callback: (match a with | .liquidate => true | _ => false)
    severity: "critical"
    ?- s1.healthySeized

/-- Mandatory liveness goal: borrower deposits collateral and executes a healthy
interest-bearing borrow without triggering seizure or insolvency. -/
def lendingLegitimateBorrowGoal : WorkflowGoal LendingState :=
  workflow_goal "legitimate-collateralized-borrow" (s : LendingState)
    description: "Vault accepts collateral deposit and healthy interest-bearing borrow"
    ?- (s.collateral ≥ 300 && s.debt ≥ 20 && s.accruedInterest > 0 && !s.healthySeized)

end VerticalPooSpec.Production.FinancialServices.LendingLiquidationFixture
