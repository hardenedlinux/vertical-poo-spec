/-
  SPDX-FileCopyrightText: 2026 hardenedlinux Linux Team and Contributors
  SPDX-License-Identifier: LGPL-2.1-or-later

  Dafny Hard-Cases Production Suite (Financial Services):
  Multi-Party Escrow & Fee-Splitting Clearing Vault — Core Model & Unbounded Proofs.

  Models four empirically documented Dafny pain points (see `lean-poo`
  `docs/business/dafny-pain-points.org` & Cassez et al. EVM/BankVault models):
  1. Reentrant callback double-release (`dafny#1152`, `dafny#4489`, `dafny#7125`);
  2. Multi-step split-escrow dual-control smurfing (single-method pre/post blind spot);
  3. Nonlinear integer-division fee-dust extraction (`dafny#1248`, `dafny#4760`, `dafny#4053`);
  4. Vacuous / over-constrained AI safety fixes breaking legitimate settlement liveness.
-/

import LeanPoo

namespace VerticalPooSpec.Production.FinancialServices.EscrowReentrancyFixture

open LeanPoo.Business
open LeanPoo.Business.Syntax
open LeanPoo.Verification

/-! ## 1. Immutable Functional Escrow State (Zero Dynamic-Frame `Repr`/`modifies` Boilerplate) -/

structure EscrowState where
  deposited : Nat
  released : Nat
  unapprovedReleased : Nat
  dualControlCap : Nat
  dualApproved : Bool
  inCallback : Bool
  feesCollected : Nat
  feeDenom : Nat
  settled : Bool
  deriving DecidableEq, Repr

inductive EscrowAction where
  | release (amt : Nat)
  | callbackRelease (amt : Nat)
  | finishCallback
  | approveDualControl
  | collectFee (amt : Nat)
  | finalize
  deriving DecidableEq, Repr

def escrowInitState : EscrowState :=
  { deposited := 200
    released := 0
    unapprovedReleased := 0
    dualControlCap := 100
    dualApproved := false
    inCallback := false
    feesCollected := 0
    feeDenom := 10
    settled := false }

def escrowIsInit (s : EscrowState) : Bool := s == escrowInitState

/-! ## 2. Nonlinear Integer-Division Fee-Dust Arithmetic (Zero SMT / Zero Z3 Timeouts) -/

/-- Buggy floor-division clearing fee: truncates micro-orders to 0 (`5 / 10 = 0`),
enabling fee-free split extraction (`fee(5) + fee(5) = 0 < 1 = fee(10)`). -/
def buggyFloorFee (amt denom : Nat) : Nat :=
  amt / denom

/-- Hardened conservative ceiling-division clearing fee: for `denom > 0`,
`ceilFee(a + b) ≤ ceilFee(a) + ceilFee(b)` holds unconditionally for ALL
unbounded `a, b, denom`, eliminating rounding-dust underpayment. -/
def hardenedCeilFee (amt denom : Nat) : Nat :=
  if denom = 0 then 0 else (amt + denom - 1) / denom

/-- **Constructive Fee-Dust Arbitrage Refutation**: under `denom = 10`, splitting
an atomic clearing order `10` into `[5, 5]` drops floor fees from `1` to `0`. -/
theorem buggy_floor_fee_dust_arbitrage_refuted :
    buggyFloorFee 5 10 + buggyFloorFee 5 10 < buggyFloorFee 10 10 := by
  decide

/-- **Unbounded Nonlinear Ceiling-Fee Subadditivity (0 SMT / 0 Z3)**:
for ALL unbounded amounts `a, b` and ANY fee denominator `d > 0`, splitting an
order NEVER reduces total fees collected (`hardenedCeilFee (a + b) d ≤
hardenedCeilFee a d + hardenedCeilFee b d`). -/
theorem hardened_ceil_fee_subadditive_unbounded (a b d : Nat) (hd : 0 < d) :
    hardenedCeilFee (a + b) d ≤ hardenedCeilFee a d + hardenedCeilFee b d := by
  have hNe : d ≠ 0 := Nat.ne_of_gt hd
  simp only [hardenedCeilFee, hNe, ↓reduceIte]
  have ha : a ≤ ((a + d - 1) / d) * d := by
    have hDivMod := Nat.div_add_mod (a + d - 1) d
    have hLt := Nat.mod_lt (a + d - 1) hd
    have hMul : d * ((a + d - 1) / d) = ((a + d - 1) / d) * d := Nat.mul_comm _ _
    omega
  have hb : b ≤ ((b + d - 1) / d) * d := by
    have hDivMod := Nat.div_add_mod (b + d - 1) d
    have hLt := Nat.mod_lt (b + d - 1) hd
    have hMul : d * ((b + d - 1) / d) = ((b + d - 1) / d) * d := Nat.mul_comm _ _
    omega
  have hab : a + b + d - 1 < (((a + d - 1) / d) + ((b + d - 1) / d) + 1) * d := by
    have hDist : (((a + d - 1) / d) + ((b + d - 1) / d) + 1) * d =
        ((a + d - 1) / d) * d + ((b + d - 1) / d) * d + d := by
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
    omega
  have hFinal : (a + b + d - 1) / d < ((a + d - 1) / d) + ((b + d - 1) / d) + 1 :=
    (Nat.div_lt_iff_lt_mul hd).mpr hab
  exact Nat.lt_succ_iff.mp hFinal

/-! ## 3. Buggy, Over-Constrained & Hardened Multi-Step Escrow Transition Systems -/

/-- Buggy escrow implementation reproducing 3 real Dafny user pitfalls:
1. Per-tx dual-control check (`amt ≤ dualControlCap`) instead of cumulative check (split smurfing);
2. External callback permitted while `inCallback = true` before settling balance (reentrancy double-release);
3. Floor-division fee (`buggyFloorFee`) enabling zero-fee split extraction. -/
def buggyEscrowStep (s : EscrowState) : List (EscrowAction × EscrowState) :=
  let relActs := [120, 60].filterMap fun amt =>
    if !s.settled && s.released + amt ≤ s.deposited && (s.dualApproved || amt ≤ s.dualControlCap) then
      some (.release amt, { s with
        released := s.released + amt
        unapprovedReleased := if s.dualApproved then s.unapprovedReleased else s.unapprovedReleased + amt
        inCallback := true })
    else none
  let cbActs :=
    if s.inCallback then
      -- Reentrant callback bug: fails to enforce mutex / balance check against pending release!
      [(.callbackRelease 60, { s with released := s.released + 60 })]
    else []
  let finCbActs :=
    if s.inCallback then [(.finishCallback, { s with inCallback := false })] else []
  let appActs :=
    if !s.dualApproved then [(.approveDualControl, { s with dualApproved := true })] else []
  let feeActs := [10, 5].map fun amt =>
    (.collectFee amt, { s with feesCollected := s.feesCollected + buggyFloorFee amt s.feeDenom })
  let settleActs :=
    if !s.settled && !s.inCallback && s.released > 0 then
      [(.finalize, { s with settled := true })]
    else []
  relActs ++ cbActs ++ finCbActs ++ appActs ++ feeActs ++ settleActs

/-- Hardened escrow implementation:
1. Enforces cumulative `unapprovedReleased + amt ≤ dualControlCap` (defeats split smurfing);
2. Checks-effects-interactions mutex (`!s.inCallback` required for release, NO `callbackRelease` mutation);
3. Conservative ceiling fee (`hardenedCeilFee`, defeats fee-dust underpayment);
4. Preserves legitimate settlement liveness. -/
def hardenedEscrowStep (s : EscrowState) : List (EscrowAction × EscrowState) :=
  let relActs := [120, 60].filterMap fun amt =>
    if !s.settled && !s.inCallback && s.released + amt ≤ s.deposited &&
       (s.dualApproved || s.unapprovedReleased + amt ≤ s.dualControlCap) then
      some (.release amt, { s with
        released := s.released + amt
        unapprovedReleased := if s.dualApproved then s.unapprovedReleased else s.unapprovedReleased + amt
        inCallback := true })
    else none
  let finCbActs :=
    if s.inCallback then [(.finishCallback, { s with inCallback := false })] else []
  let appActs :=
    if !s.dualApproved then [(.approveDualControl, { s with dualApproved := true })] else []
  let feeActs := [10, 5].map fun amt =>
    (.collectFee amt, { s with feesCollected := s.feesCollected + hardenedCeilFee amt s.feeDenom })
  let settleActs :=
    if !s.settled && !s.inCallback && s.released > 0 then
      [(.finalize, { s with settled := true })]
    else []
  relActs ++ finCbActs ++ appActs ++ feeActs ++ settleActs

/-- Over-constrained AI "fake-safe" mutant: freezes every release so safety
invariants hold vacuously, yet legitimate escrow settlement can never complete! -/
def overConstrainedEscrowStep (_s : EscrowState) : List (EscrowAction × EscrowState) :=
  []

/-! ## 4. Unbounded Conservation & Split-Safety Inductive Proofs (`0 sorryAx`) -/

def escrowInvariant (s : EscrowState) : Prop :=
  s.released ≤ s.deposited ∧
    (s.dualApproved = false → s.unapprovedReleased ≤ s.dualControlCap)

theorem hardenedEscrowStep_preserves_invariant (s s' : EscrowState) (a : EscrowAction)
    (hInv : escrowInvariant s)
    (hStep : (a, s') ∈ hardenedEscrowStep s) :
    escrowInvariant s' := by
  rcases hInv with ⟨hRel, hUnapp⟩
  unfold hardenedEscrowStep at hStep
  simp only [List.mem_append, List.mem_filterMap, List.mem_cons, List.not_mem_nil,
    or_false, List.mem_map] at hStep
  rcases hStep with ((((hR | hF) | hA) | hFee) | hSet)
  · rcases hR with ⟨amt, _, hOpt⟩
    split at hOpt
    · rename_i hCond
      simp only [Option.some.injEq, Prod.mk.injEq] at hOpt
      rcases hOpt with ⟨_, rfl⟩
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, Bool.or_eq_true] at hCond
      rcases hCond with ⟨⟨⟨_, _⟩, hLeDep⟩, hDualOrCap⟩
      refine ⟨hLeDep, fun hNoDual => ?_⟩
      dsimp only at hNoDual ⊢
      rcases hDualOrCap with hD | hCap
      · rw [hNoDual] at hD; cases hD
      · rw [hNoDual]; exact hCap
    · cases hOpt
  · split at hF
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hF
      rcases hF with ⟨_, rfl⟩
      exact ⟨hRel, hUnapp⟩
    · simp at hF
  · split at hA
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hA
      rcases hA with ⟨_, rfl⟩
      exact ⟨hRel, fun h => by cases h⟩
    · simp at hA
  · rcases hFee with ⟨amt, _, hEq⟩
    simp only [Prod.mk.injEq] at hEq
    rcases hEq with ⟨_, rfl⟩
    exact ⟨hRel, hUnapp⟩
  · split at hSet
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hSet
      rcases hSet with ⟨_, rfl⟩
      exact ⟨hRel, hUnapp⟩
    · simp at hSet

/-- **Unbounded Multi-Step Safety Theorem**: across ANY arbitrary finite
sequence of actions starting from `escrowInitState`, `hardenedEscrowStep` never
over-releases deposited funds and never breaches unapproved dual-control caps. -/
theorem hardenedEscrow_reachable_preserves_invariant :
    ∀ s, Reachable escrowIsInit (fun s a s' => (a, s') ∈ hardenedEscrowStep s) s →
      escrowInvariant s := by
  intro s hReach
  induction hReach with
  | init hInit =>
      have hEq : _ = escrowInitState := eq_of_beq hInit
      rw [hEq]
      exact ⟨by decide, fun _ => by decide⟩
  | step _ hStep ih =>
      exact hardenedEscrowStep_preserves_invariant _ _ _ ih hStep

/-! ## 5. Declarative `LeanPoo.Business` Spec & Prolog-Style Design Laws -/

def escrowBusinessSpec : BusinessSpec EscrowState EscrowAction where
  name := "financial-escrow-clearing-spec"
  protocol :=
    { inv := escrowInvariant
      authorized := fun s a => ∃ s', (a, s') ∈ hardenedEscrowStep s
      transition := fun s a s' => (a, s') ∈ hardenedEscrowStep s
      step_sound := fun s a s' hInv _ hStep =>
        hardenedEscrowStep_preserves_invariant s s' a hInv hStep }
  threats :=
    [ { name := "escrow-over-release-drain"
        isAttack := fun s => s.released > s.deposited
        severity := "critical" },
      { name := "escrow-unapproved-cap-breach"
        isAttack := fun s => !s.dualApproved && s.unapprovedReleased > s.dualControlCap
        severity := "critical" } ]
  assumptions := ["settlement-counterparty-authenticated"]
  guarantees := ["escrow-conservation", "dual-control-cumulative-cap", "subadditive-clearing-fee"]

/-- Declarative split-order bypass law catching dual-control smurfing. -/
def escrowSplitSmurfingLaw : SplitBypassLaw EscrowState EscrowAction :=
  split_law "escrow-dual-control-split-smurfing" (s0 : EscrowState) (s1 : EscrowState) (_big : EscrowAction)
    severity: "critical"
    ?- (!s1.dualApproved && s1.unapprovedReleased > s0.dualControlCap)

/-- Declarative 2-sequence reentrancy double-release arbitrage law. -/
def escrowReentrancyArbitrageLaw : SequenceArbitrageLaw EscrowState EscrowAction :=
  arbitrage_law "escrow-reentrant-callback-double-release" (s0 : EscrowState) (s1 : EscrowState) (s2 : EscrowState)
    kind: "reentrancy-double-release"
    severity: "critical"
    ?- (s2.released > s1.released && s2.released > s0.deposited)

/-- Declarative 2-sequence nonlinear fee-dust underpayment arbitrage law. -/
def escrowFeeDustArbitrageLaw : SequenceArbitrageLaw EscrowState EscrowAction :=
  arbitrage_law "escrow-floor-fee-dust-underpayment" (_s0 : EscrowState) (s1 : EscrowState) (s2 : EscrowState)
    kind: "fee-dust-underpayment"
    severity: "critical"
    ?- (s2.feesCollected < s1.feesCollected)

/-- Native Wave 15 `rounding_law` catching split-fee truncation (`direction: lower`). -/
def escrowFloorFeeRoundingLaw : RoundingArbitrageLaw EscrowState EscrowAction :=
  rounding_law "escrow-floor-fee-rounding-dust" (s : EscrowState)
    metric: s.feesCollected
    direction: lower
    severity: "critical"

/-- Native Wave 15 `reentrancy_law` catching reentrant callback double-release. -/
def escrowCallbackReentrancyLaw : ReentrancyInteractionLaw EscrowState EscrowAction :=
  reentrancy_law "escrow-callback-reentrancy-drain" (a : EscrowAction) (s0 : EscrowState) (s1 : EscrowState)
    callback: (match a with | .callbackRelease _ => true | _ => false)
    severity: "critical"
    ?- (s1.released > s0.deposited)

/-- Mandatory business workflow liveness goal defeating AI over-constraining. -/
def escrowLegitimateSettlementGoal : WorkflowGoal EscrowState :=
  workflow_goal "legitimate-escrow-settled" (s : EscrowState)
    description: "Escrow releases within dual-control cap, finishes callback cleanly, and reaches settled state"
    ?- (s.settled && s.released > 0 && s.released ≤ s.deposited && !s.inCallback)

end VerticalPooSpec.Production.FinancialServices.EscrowReentrancyFixture
