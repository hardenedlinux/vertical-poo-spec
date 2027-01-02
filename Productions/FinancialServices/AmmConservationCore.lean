/-
  SPDX-FileCopyrightText: 2026 hardenedlinux Linux Team and Contributors
  SPDX-License-Identifier: LGPL-2.1-or-later

  Dafny Hard-Cases Production Suite #2 (Financial Services):
  Constant-Product AMM Rounding Drainage & Cross-Account Transfer Aliasing
  (`Productions/FinancialServices/AmmConservationCore.lean`).

  Reproduces two notorious Dafny/Z3 pain points from empirical user issues
  (`dafny#1248`, `#4760`, `#4053` nonlinear integer division/multiplication;
  `dafny#1152`, `#1764` map/object aliasing on `from == to` self-transfers):
  1. Nonlinear constant-product invariant `x * y >= k` proved UNBOUNDED inside
     Lean's kernel (`0 Z3`, `0 sorryAx`) while refuting ceil-rounded swap dust;
  2. Cross-account transfer aliasing (`from == to`) self-transfer inflation
     refuted constructively on the buggy mutant and proved supply-exact on
     the hardened implementation for ALL unbounded balances.
-/

import LeanPoo

namespace VerticalPooSpec.Production.FinancialServices.AmmConservationFixture

open LeanPoo.Business
open LeanPoo.Business.Syntax
open LeanPoo.Verification

/-! ## 1. AMM Pool & Dual-Account Ledger State -/

structure AmmState where
  reserveX : Nat
  reserveY : Nat
  minK : Nat
  userOutX : Nat
  balA : Nat
  balB : Nat
  totalSupply : Nat
  deriving DecidableEq, Repr

inductive AmmAction where
  | swapYForX (dy : Nat)
  | transfer (fromA : Bool) (toA : Bool) (amt : Nat)
  deriving DecidableEq, Repr

def ammInitState : AmmState :=
  { reserveX := 50
    reserveY := 100
    minK := 5000
    userOutX := 0
    balA := 100
    balB := 100
    totalSupply := 200 }

def ammIsInit (s : AmmState) : Bool := s == ammInitState

/-! ## 2. Nonlinear Constant-Product AMM Arithmetic (Zero SMT / Zero Z3 Timeouts) -/

/-- Buggy ceiling-rounded swap output: rounds UP in the trader's favor, leaking
pool dust on split swaps and breaking `x' * y' ≥ x * y`. -/
def buggySwapOut (x y dy : Nat) : Nat :=
  if y + dy = 0 then 0 else (x * dy + (y + dy) - 1) / (y + dy)

/-- Hardened floor-rounded constant-product swap output: `dx = ⌊(x * dy) / (y + dy)⌋`. -/
def hardenedSwapOut (x y dy : Nat) : Nat :=
  (x * dy) / (y + dy)

/-- **Constructive AMM Rounding-Dust Refutation**: on a 50:100 pool (`k = 5000`),
splitting `dy = 10` into `[5, 5]` under `buggySwapOut` yields strictly more
output (`3 + 3 = 6 > 5`) and drains `reserveX * reserveY` below `5000`
(`44 * 110 = 4840 < 5000`). -/
theorem buggy_amm_ceil_rounding_breaks_k :
    let dx1 := buggySwapOut 50 100 5
    let dx2 := buggySwapOut (50 - dx1) 105 5
    dx1 + dx2 > buggySwapOut 50 100 10 ∧ (50 - dx1 - dx2) * 110 < 50 * 100 := by
  decide

/-- **Unbounded Nonlinear Constant-Product Theorem (0 Z3 / 0 SMT)**:
for ALL unbounded reserves `x, y` (`0 < y`) and ANY input `dy : Nat`,
floor-rounded `hardenedSwapOut x y dy` strictly preserves `(x - dx) * (y + dy) ≥ x * y`
and `dx ≤ x`. -/
theorem hardened_amm_constant_product_unbounded (x y dy : Nat) (hy : 0 < y) :
    hardenedSwapOut x y dy ≤ x ∧
      x * y ≤ (x - hardenedSwapOut x y dy) * (y + dy) := by
  have hPos : 0 < y + dy := by omega
  have hMulLe : hardenedSwapOut x y dy * (y + dy) ≤ x * dy := by
    unfold hardenedSwapOut
    rw [Nat.mul_comm]
    exact Nat.mul_div_le (x * dy) (y + dy)
  have hDxLe : hardenedSwapOut x y dy ≤ x := by
    have hBound : x * dy ≤ x * (y + dy) := Nat.mul_le_mul_left x (Nat.le_add_left dy y)
    have hProd : hardenedSwapOut x y dy * (y + dy) ≤ x * (y + dy) := Nat.le_trans hMulLe hBound
    exact Nat.le_of_mul_le_mul_right hProd hPos
  refine ⟨hDxLe, ?_⟩
  rw [Nat.sub_mul, Nat.mul_add]
  omega

/-! ## 3. Buggy (Ceil-Dust + Self-Transfer Aliasing) vs Hardened AMM Transition Systems -/

/-- Buggy AMM + ledger transition system reproducing TWO classic Dafny traps:
1. Ceil-rounded swap output (`buggySwapOut`) leaks pool reserve dust on split swaps;
2. Naive read-debit-credit transfer without `from == to` aliasing guard inflates
   `balA` by `+amt` on self-transfer (`transfer true true amt`). -/
def buggyAmmStep (s : AmmState) : List (AmmAction × AmmState) :=
  let swapActs := [10, 5].filterMap fun dy =>
    let dx := buggySwapOut s.reserveX s.reserveY dy
    if s.reserveY > 0 && dx ≤ s.reserveX then
      some (.swapYForX dy, { s with
        reserveX := s.reserveX - dx
        reserveY := s.reserveY + dy
        userOutX := s.userOutX + dx })
    else none
  let selfTransferActs :=
    if s.balA ≥ 40 then
      -- Classic Dafny aliasing bug: reads `orig := s.balA`, debits `orig - 40`, then
      -- credits `orig + 40` into the SAME aliased slot, silently minting +40 supply!
      [(.transfer true true 40, { s with balA := s.balA + 40 })]
    else []
  let crossTransferActs :=
    if s.balA ≥ 40 then
      [(.transfer true false 40, { s with balA := s.balA - 40, balB := s.balB + 40 })]
    else []
  swapActs ++ selfTransferActs ++ crossTransferActs

/-- Hardened AMM + ledger transition system:
1. Floor-rounded `hardenedSwapOut` preserving `reserveX * reserveY ≥ minK` unconditionally;
2. Explicit aliasing guard (`from == to` is a conservation-exact no-op). -/
def hardenedAmmStep (s : AmmState) : List (AmmAction × AmmState) :=
  let swapActs := [10, 5].filterMap fun dy =>
    let dx := hardenedSwapOut s.reserveX s.reserveY dy
    if s.reserveY > 0 && dx ≤ s.reserveX then
      some (.swapYForX dy, { s with
        reserveX := s.reserveX - dx
        reserveY := s.reserveY + dy
        userOutX := s.userOutX + dx })
    else none
  let selfTransferActs :=
    if s.balA ≥ 40 then
      [(.transfer true true 40, s)]
    else []
  let crossTransferActs :=
    if s.balA ≥ 40 then
      [(.transfer true false 40, { s with balA := s.balA - 40, balB := s.balB + 40 })]
    else []
  swapActs ++ selfTransferActs ++ crossTransferActs

/-! ## 4. Unbounded Conservation & Constant-Product Inductive Proofs (`0 sorryAx`) -/

def ammInvariant (s : AmmState) : Prop :=
  0 < s.reserveY ∧ s.minK ≤ s.reserveX * s.reserveY ∧ s.balA + s.balB = s.totalSupply

theorem hardenedAmmStep_preserves_invariant (s s' : AmmState) (a : AmmAction)
    (hInv : ammInvariant s)
    (hStep : (a, s') ∈ hardenedAmmStep s) :
    ammInvariant s' := by
  rcases hInv with ⟨hPosY, hK, hSup⟩
  unfold hardenedAmmStep at hStep
  simp only [List.mem_append, List.mem_filterMap, List.mem_cons, List.not_mem_nil, or_false] at hStep
  rcases hStep with ((hSwap | hSelf) | hCross)
  · rcases hSwap with ⟨dy, _, hOpt⟩
    split at hOpt
    · simp only [Option.some.injEq, Prod.mk.injEq] at hOpt
      rcases hOpt with ⟨_, rfl⟩
      have hConst := (hardened_amm_constant_product_unbounded s.reserveX s.reserveY dy hPosY).2
      exact ⟨Nat.add_pos_left hPosY dy, Nat.le_trans hK hConst, hSup⟩
    · cases hOpt
  · split at hSelf
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hSelf
      rcases hSelf with ⟨_, rfl⟩
      exact ⟨hPosY, hK, hSup⟩
    · simp at hSelf
  · split at hCross
    · rename_i hGe
      have hGeNat : 40 ≤ s.balA := hGe
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hCross
      rcases hCross with ⟨_, rfl⟩
      dsimp only [ammInvariant]
      exact ⟨hPosY, hK, by omega⟩
    · simp at hCross

/-- **Unbounded Multi-Step AMM & Ledger Conservation Theorem**: across ANY
arbitrary finite sequence of swaps and transfers (including aliased
self-transfers), `hardenedAmmStep` preserves `reserveX * reserveY ≥ minK` and
exact supply conservation `balA + balB = totalSupply`. -/
theorem hardenedAmm_reachable_preserves_invariant :
    ∀ s, Reachable ammIsInit (fun s a s' => (a, s') ∈ hardenedAmmStep s) s →
      ammInvariant s := by
  intro s hReach
  induction hReach with
  | init hInit =>
      have hEq : _ = ammInitState := eq_of_beq hInit
      rw [hEq]
      exact ⟨by decide, by decide, by decide⟩
  | step _ hStep ih =>
      exact hardenedAmmStep_preserves_invariant _ _ _ ih hStep

/-! ## 5. Declarative `LeanPoo.Business` Spec & Native Wave 15 Design Laws -/

def ammBusinessSpec : BusinessSpec AmmState AmmAction where
  name := "financial-amm-conservation-spec"
  protocol :=
    { inv := ammInvariant
      authorized := fun s a => ∃ s', (a, s') ∈ hardenedAmmStep s
      transition := fun s a s' => (a, s') ∈ hardenedAmmStep s
      step_sound := fun s a s' hInv _ hStep =>
        hardenedAmmStep_preserves_invariant s s' a hInv hStep }
  threats :=
    [ { name := "amm-constant-product-drained"
        isAttack := fun s => s.reserveX * s.reserveY < s.minK
        severity := "critical" },
      { name := "ledger-self-transfer-inflation"
        isAttack := fun s => s.balA + s.balB != s.totalSupply
        severity := "critical" } ]
  assumptions := ["pool-reserves-initialized-positive"]
  guarantees := ["constant-product-unbounded", "self-transfer-aliasing-conservation"]

/-- Native Wave 15 `rounding_law`: split swaps MUST NOT extract strictly higher
`userOutX` than a single atomic swap (`direction: higher`). -/
def ammSwapRoundingLaw : RoundingArbitrageLaw AmmState AmmAction :=
  rounding_law "amm-split-swap-rounding-drainage" (s : AmmState)
    metric: s.userOutX
    direction: higher
    severity: "critical"

/-- Native Wave 15 `reentrancy_law`: aliased self-transfer (`fromA == toA`)
MUST NOT inflate total ledger supply. -/
def ammSelfTransferAliasingLaw : ReentrancyInteractionLaw AmmState AmmAction :=
  reentrancy_law "amm-self-transfer-aliasing-inflation" (a : AmmAction) (s0 : AmmState) (s1 : AmmState)
    callback: (match a with | .transfer f t _ => f == t | _ => false)
    severity: "critical"
    ?- (s1.balA + s1.balB > s0.totalSupply)

/-- Mandatory liveness goal: legitimate swap + cross-account transfer succeeds
without breaking constant-product or supply conservation. -/
def ammLegitimateTradeGoal : WorkflowGoal AmmState :=
  workflow_goal "legitimate-amm-trade-and-transfer" (s : AmmState)
    description: "Pool completes a swap and cross-account transfer while preserving k and supply"
    ?- (s.userOutX > 0 && s.balB > 100 && s.reserveX * s.reserveY ≥ s.minK && s.balA + s.balB == s.totalSupply)

end VerticalPooSpec.Production.FinancialServices.AmmConservationFixture
