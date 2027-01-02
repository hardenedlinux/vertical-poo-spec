/-
  SPDX-FileCopyrightText: 2026 hardenedlinux Linux Team and Contributors
  SPDX-License-Identifier: LGPL-2.1-or-later

  Dafny Hard-Cases Production Suite (Financial Services):
  `LeanPoo.Challenge` `"design-challenge"` Probes, Stateful
  Fail-Closed Laws & Dynamic JSON-POO Scheduling.
-/

import LeanPoo.Evolution
import Productions.FinancialServices.EscrowReentrancyCore

namespace VerticalPooSpec.Production.FinancialServices.EscrowReentrancyFixture

open Lean (Json)
open LeanPoo.Business
open LeanPoo.Verification
open LeanPoo.Challenge
open LeanPoo.Quint.Itf

/-! ## 1. Stateful Fail-Closed & Frame Preservation Law (Zero `native_decide`) -/

def escrowReleaseStatefulStep (s : EscrowState) (amt : Nat) :
    EscrowState × Except String EscrowState :=
  if s.settled || s.inCallback || s.released + amt > s.deposited ||
     (!s.dualApproved && s.unapprovedReleased + amt > s.dualControlCap) then
    (s, .error "escrow-release-rejected-fail-closed")
  else
    let s' : EscrowState :=
      { s with
        released := s.released + amt
        unapprovedReleased := if s.dualApproved then s.unapprovedReleased else s.unapprovedReleased + amt
        inCallback := true }
    (s', .ok s')

def escrowStatefulFailClosedLaw :
    StatefulFailClosedLaw EscrowState Nat String EscrowState where
  name := "escrow-release-stateful-fail-closed"
  inv := fun s => escrowInvariant s
  nominalDomain := fun s amt =>
    s.settled = false ∧ s.inCallback = false ∧ s.released + amt ≤ s.deposited ∧
      (s.dualApproved = true ∨ s.unapprovedReleased + amt ≤ s.dualControlCap)
  faultDomain := fun s amt =>
    s.settled = true ∨ s.inCallback = true ∨ s.released + amt > s.deposited ∨
      (s.dualApproved = false ∧ s.unapprovedReleased + amt > s.dualControlCap)
  step := escrowReleaseStatefulStep
  witnessState := escrowInitState
  witnessNominal := 60
  witnessFault := 120
  witnessState_inv := ⟨by decide, fun _ => by decide⟩
  witnessNominal_ok := ⟨rfl, rfl, by decide, Or.inr (by decide)⟩
  witnessFault_ok := Or.inr (Or.inr (Or.inr ⟨rfl, by decide⟩))
  fault_frames_and_errors := by
    intro s amt _ hFault
    unfold escrowReleaseStatefulStep
    have hCond :
        (s.settled || s.inCallback || decide (s.released + amt > s.deposited) ||
          (!s.dualApproved && decide (s.unapprovedReleased + amt > s.dualControlCap))) = true := by
      rcases hFault with hSet | hCb | hDep | ⟨hNoDual, hCap⟩
      · simp [hSet]
      · simp [hCb]
      · simp [hDep]
      · simp [hNoDual, hCap]
    simp [hCond]
  nominal_preserves := by
    intro s amt _ hNom
    rcases hNom with ⟨hNotSet, hNotCb, hLeDep, hCapOk⟩
    unfold escrowReleaseStatefulStep
    have hCond :
        (s.settled || s.inCallback || decide (s.released + amt > s.deposited) ||
          (!s.dualApproved && decide (s.unapprovedReleased + amt > s.dualControlCap))) = false := by
      rcases hCapOk with hD | hCap
      · simp [hNotSet, hNotCb, Nat.not_lt.mpr hLeDep, hD]
      · simp [hNotSet, hNotCb, Nat.not_lt.mpr hLeDep, Nat.not_lt.mpr hCap]
    simp only [hCond, Bool.false_eq_true, ↓reduceIte]
    refine ⟨⟨hLeDep, fun hNoDual => ?_⟩, _, rfl⟩
    dsimp only at hNoDual ⊢
    rcases hCapOk with hD | hCap
    · rw [hNoDual] at hD; cases hD
    · rw [hNoDual]; exact hCap

/-! ## 2. `DesignChallengeProbe` Suite (Split, Reentrancy, Fee-Dust & Liveness) -/

def escrowSeedTraces : List (AttackTrace EscrowState EscrowAction) :=
  [{ initial := escrowInitState, steps := [] }]

private def encodeSplitWit (w : Oracle.SplitBypassWitness EscrowState EscrowAction) : Json :=
  Json.mkObj [("splitSteps", Lean.toJson w.splitSteps.length)]

private def encodeArbWit (w : Oracle.SequenceArbitrageWitness EscrowState EscrowAction) : Json :=
  Json.mkObj
    [ ("branchALen", Lean.toJson w.branchA.length),
      ("branchBLen", Lean.toJson w.branchB.length) ]

private def encodeRoundingWit (w : Oracle.RoundingArbitrageWitness EscrowState EscrowAction) : Json :=
  Json.mkObj
    [ ("atomicMetric", Lean.toJson w.atomicNext.feesCollected),
      ("splitMetric", Lean.toJson w.splitFinalState.feesCollected) ]

private def encodeReentrancyWit (w : Oracle.ReentrancyWitness EscrowState EscrowAction) : Json :=
  Json.mkObj
    [ ("interleavedSteps", Lean.toJson w.interleavedSteps.length),
      ("finalReleased", Lean.toJson w.finalState.released) ]

private def decodeEscrowItfState (st : ItfState) : Option EscrowState := do
  let rel ← st.getInt? "released"
  let unapp ← st.getInt? "unapprovedReleased"
  let inCb ← st.getBool? "inCallback"
  pure { escrowInitState with released := rel.toNat, unapprovedReleased := unapp.toNat, inCallback := inCb }

private def decodeEscrowItfAction : Option String → Option EscrowAction
  | some "release60" => some (.release 60)
  | some "callbackRelease60" => some (.callbackRelease 60)
  | some "finishCallback" => some .finishCallback
  | _ => none

private def mkEscrowItfState (idx : Nat) (act? : Option String) (rel unapp : Nat) (inCb : Bool) : ItfState :=
  { index := idx
    actionTaken? := act?
    slots :=
      [ ("released", .int (Int.ofNat rel)),
        ("unapprovedReleased", .int (Int.ofNat unapp)),
        ("inCallback", .bool inCb) ] }

/-- Concrete Quint/TLC-style ITF counterexample trace exposing reentrant callback
over-release (`released = 240 > deposited = 200`) on `buggyEscrowStep`. -/
def escrowReentrancyItfTrace : ItfTrace :=
  { format := "ITF"
    status := "violation"
    source := "Productions/FinancialServices/escrow_reentrancy.qnt"
    vars := ["released", "unapprovedReleased", "inCallback"]
    states :=
      [ mkEscrowItfState 0 none 0 0 false,
        mkEscrowItfState 1 (some "release60") 60 60 true,
        mkEscrowItfState 2 (some "callbackRelease60") 120 60 true,
        mkEscrowItfState 3 (some "callbackRelease60") 180 60 true,
        mkEscrowItfState 4 (some "callbackRelease60") 240 60 true ] }

-- Reentrancy pairs (`[release 60]` = 60 vs `[release 60, callbackRelease 60 × 3]` = 240 > 200 deposited!)
private def reentrancyPairs : List (List EscrowAction × List EscrowAction) :=
  [([.release 60], [.release 60, .callbackRelease 60, .callbackRelease 60, .callbackRelease 60])]

-- Reentrancy callback sequences
private def reentrancyCallbackSeqs : List (List EscrowAction) :=
  [[.release 60, .callbackRelease 60, .callbackRelease 60, .callbackRelease 60]]

-- Rounding-arbitrage candidates (atomic `collectFee 10` vs split `[collectFee 5, collectFee 5]`)
private def feeRoundingCands : List (EscrowAction × List EscrowAction) :=
  [(.collectFee 10, [.collectFee 5, .collectFee 5])]

-- Fee-dust pairs (`[collectFee 10]` vs `[collectFee 5, collectFee 5]`)
private def feeDustPairs : List (List EscrowAction × List EscrowAction) :=
  [([.collectFee 10], [.collectFee 5, .collectFee 5])]

-- Split-smurfing pairs (atomic `release 120` blocked; `[release 60, finishCallback, release 60]` bypasses)
private def splitSmurfingCands : List (EscrowAction × List EscrowAction) :=
  [(.release 120, [.release 60, .finishCallback, .release 60])]

-- Probes against BUGGY escrow (all 3 design flaws MUST be refuted!)
def buggyEscrowSplitProbe : Strengthening.DesignChallengeProbe :=
  Strengthening.DesignChallengeProbe.ofSplitBypass
    "escrow-split-smurfing" escrowSplitSmurfingLaw "buggy-escrow"
    escrowIsInit buggyEscrowStep escrowSeedTraces splitSmurfingCands encodeSplitWit

def buggyEscrowReentrancyProbe : Strengthening.DesignChallengeProbe :=
  Strengthening.DesignChallengeProbe.ofSequenceArbitrage
    "escrow-reentrancy-double-release" escrowReentrancyArbitrageLaw "buggy-escrow"
    escrowIsInit buggyEscrowStep escrowSeedTraces reentrancyPairs encodeArbWit

def buggyEscrowFeeDustProbe : Strengthening.DesignChallengeProbe :=
  Strengthening.DesignChallengeProbe.ofSequenceArbitrage
    "escrow-floor-fee-dust" escrowFeeDustArbitrageLaw "buggy-escrow"
    escrowIsInit buggyEscrowStep escrowSeedTraces feeDustPairs encodeArbWit

-- Native design-challenge probes against BUGGY escrow (rounding arbitrage, reentrancy bypass, zero-trust ITF replay)
def buggyEscrowRoundingProbe : Strengthening.DesignChallengeProbe :=
  Strengthening.DesignChallengeProbe.ofRoundingArbitrage
    "escrow-floor-fee-rounding" escrowFloorFeeRoundingLaw "buggy-escrow"
    escrowIsInit buggyEscrowStep escrowSeedTraces feeRoundingCands encodeRoundingWit

def buggyEscrowReentrancyBypassProbe : Strengthening.DesignChallengeProbe :=
  Strengthening.DesignChallengeProbe.ofReentrancyBypass
    "escrow-callback-reentrancy-bypass" escrowCallbackReentrancyLaw "buggy-escrow"
    escrowIsInit buggyEscrowStep escrowSeedTraces reentrancyCallbackSeqs encodeReentrancyWit

def buggyEscrowItfProbe : Strengthening.DesignChallengeProbe :=
  Strengthening.DesignChallengeProbe.ofItfRefutation
    "escrow-tlc-itf-replay" escrowBusinessSpec
    (CheckedSystem.ofForwardStep "buggy-escrow" escrowIsInit buggyEscrowStep)
    decodeEscrowItfState decodeEscrowItfAction [escrowReentrancyItfTrace]

-- Probes against OVER-CONSTRAINED AI mutant (liveness MUST fail closed!)
def overConstrainedEscrowLivenessProbe : Strengthening.DesignChallengeProbe :=
  Strengthening.DesignChallengeProbe.ofWorkflowLiveness
    "escrow-legitimate-settlement" escrowBusinessSpec "overconstrained-escrow"
    escrowIsInit overConstrainedEscrowStep [escrowInitState] escrowLegitimateSettlementGoal

-- Probes against HARDENED escrow (all 3 exploits survive & liveness certified!)
def hardenedEscrowSplitProbe : Strengthening.DesignChallengeProbe :=
  Strengthening.DesignChallengeProbe.ofSplitBypass
    "escrow-split-smurfing" escrowSplitSmurfingLaw "hardened-escrow"
    escrowIsInit hardenedEscrowStep escrowSeedTraces splitSmurfingCands encodeSplitWit

def hardenedEscrowReentrancyProbe : Strengthening.DesignChallengeProbe :=
  Strengthening.DesignChallengeProbe.ofSequenceArbitrage
    "escrow-reentrancy-double-release" escrowReentrancyArbitrageLaw "hardened-escrow"
    escrowIsInit hardenedEscrowStep escrowSeedTraces reentrancyPairs encodeArbWit

def hardenedEscrowFeeDustProbe : Strengthening.DesignChallengeProbe :=
  Strengthening.DesignChallengeProbe.ofSequenceArbitrage
    "escrow-floor-fee-dust" escrowFeeDustArbitrageLaw "hardened-escrow"
    escrowIsInit hardenedEscrowStep escrowSeedTraces feeDustPairs encodeArbWit

def hardenedEscrowLivenessProbe : Strengthening.DesignChallengeProbe :=
  Strengthening.DesignChallengeProbe.ofWorkflowLiveness
    "escrow-legitimate-settlement" escrowBusinessSpec "hardened-escrow"
    escrowIsInit hardenedEscrowStep [escrowInitState] escrowLegitimateSettlementGoal

def hardenedEscrowRoundingProbe : Strengthening.DesignChallengeProbe :=
  Strengthening.DesignChallengeProbe.ofRoundingArbitrage
    "escrow-floor-fee-rounding" escrowFloorFeeRoundingLaw "hardened-escrow"
    escrowIsInit hardenedEscrowStep escrowSeedTraces feeRoundingCands encodeRoundingWit

def hardenedEscrowReentrancyBypassProbe : Strengthening.DesignChallengeProbe :=
  Strengthening.DesignChallengeProbe.ofReentrancyBypass
    "escrow-callback-reentrancy-bypass" escrowCallbackReentrancyLaw "hardened-escrow"
    escrowIsInit hardenedEscrowStep escrowSeedTraces reentrancyCallbackSeqs encodeReentrancyWit

def hardenedEscrowItfProbe : Strengthening.DesignChallengeProbe :=
  Strengthening.DesignChallengeProbe.ofItfRefutation
    "escrow-tlc-itf-replay" escrowBusinessSpec
    (CheckedSystem.ofForwardStep "hardened-escrow" escrowIsInit hardenedEscrowStep)
    decodeEscrowItfState decodeEscrowItfAction [escrowReentrancyItfTrace]

/-! ## 3. Kernel-Proved Disproof & Liveness Theorems (`0 sorryAx`, `0 native_decide`) -/

theorem buggy_escrow_split_smurfing_disproved :
    ∃ w : Oracle.SplitBypassWitness EscrowState EscrowAction,
      Oracle.verifySplitBypass escrowSplitSmurfingLaw
        (CheckedSystem.ofForwardStep "buggy-escrow" escrowIsInit buggyEscrowStep)
        (Oracle.forwardActionBlocked buggyEscrowStep) w = true :=
  Strengthening.DesignChallengeProbe.ofSplitBypass_refuted_disproves
    "escrow-split-smurfing" escrowSplitSmurfingLaw "buggy-escrow"
    escrowIsInit buggyEscrowStep escrowSeedTraces splitSmurfingCands encodeSplitWit {} _ _ _ rfl

theorem buggy_escrow_reentrancy_disproved :
    ∃ w : Oracle.SequenceArbitrageWitness EscrowState EscrowAction,
      Oracle.verifySequenceArbitrage escrowReentrancyArbitrageLaw
        (CheckedSystem.ofForwardStep "buggy-escrow" escrowIsInit buggyEscrowStep) w = true :=
  Strengthening.DesignChallengeProbe.ofSequenceArbitrage_refuted_disproves
    "escrow-reentrancy-double-release" escrowReentrancyArbitrageLaw "buggy-escrow"
    escrowIsInit buggyEscrowStep escrowSeedTraces reentrancyPairs encodeArbWit {} _ _ _ rfl

theorem buggy_escrow_fee_dust_disproved :
    ∃ w : Oracle.SequenceArbitrageWitness EscrowState EscrowAction,
      Oracle.verifySequenceArbitrage escrowFeeDustArbitrageLaw
        (CheckedSystem.ofForwardStep "buggy-escrow" escrowIsInit buggyEscrowStep) w = true :=
  Strengthening.DesignChallengeProbe.ofSequenceArbitrage_refuted_disproves
    "escrow-floor-fee-dust" escrowFeeDustArbitrageLaw "buggy-escrow"
    escrowIsInit buggyEscrowStep escrowSeedTraces feeDustPairs encodeArbWit {} _ _ _ rfl

theorem hardened_escrow_liveness_certified :
    ∃ s, Reachable escrowIsInit (fun s a s' => (a, s') ∈ hardenedEscrowStep s) s ∧
      escrowBusinessSpec.anyThreatActive s = false ∧
      escrowLegitimateSettlementGoal.isReached s = true :=
  Strengthening.DesignChallengeProbe.ofWorkflowLiveness_survived_certifies
    "escrow-legitimate-settlement" escrowBusinessSpec "hardened-escrow"
    escrowIsInit hardenedEscrowStep [escrowInitState] escrowLegitimateSettlementGoal {} _ _ rfl

theorem buggy_escrow_rounding_arbitrage_disproved :
    ∃ w : Oracle.RoundingArbitrageWitness EscrowState EscrowAction,
      Oracle.verifyRoundingArbitrage escrowFloorFeeRoundingLaw
        (CheckedSystem.ofForwardStep "buggy-escrow" escrowIsInit buggyEscrowStep) w = true :=
  Strengthening.DesignChallengeProbe.ofRoundingArbitrage_refuted_disproves
    "escrow-floor-fee-rounding" escrowFloorFeeRoundingLaw "buggy-escrow"
    escrowIsInit buggyEscrowStep escrowSeedTraces feeRoundingCands encodeRoundingWit {} _ _ _ rfl

theorem buggy_escrow_reentrancy_bypass_disproved :
    ∃ w : Oracle.ReentrancyWitness EscrowState EscrowAction,
      Oracle.verifyReentrancyBypass escrowCallbackReentrancyLaw
        (CheckedSystem.ofForwardStep "buggy-escrow" escrowIsInit buggyEscrowStep) w = true :=
  Strengthening.DesignChallengeProbe.ofReentrancyBypass_refuted_disproves
    "escrow-callback-reentrancy-bypass" escrowCallbackReentrancyLaw "buggy-escrow"
    escrowIsInit buggyEscrowStep escrowSeedTraces reentrancyCallbackSeqs encodeReentrancyWit {} _ _ _ rfl

theorem buggy_escrow_itf_disproved :
    ¬ (∀ s, Reachable escrowIsInit (fun s a s' => (a, s') ∈ buggyEscrowStep s) s →
        escrowBusinessSpec.anyThreatActive s = false) :=
  Strengthening.DesignChallengeProbe.ofItfRefutation_refuted_disproves
    "escrow-tlc-itf-replay" escrowBusinessSpec
    (CheckedSystem.ofForwardStep "buggy-escrow" escrowIsInit buggyEscrowStep)
    decodeEscrowItfState decodeEscrowItfAction [escrowReentrancyItfTrace] {} _ _ _ rfl

/-! ## 4. Inductive, Liveness & Assumption Refutation Probes (`inductive-gap`, `griefing-liveness`, `assumption-stress`) -/

private def escrowBoolInv (s : EscrowState) : Bool :=
  decide (s.released ≤ s.deposited) && decide (s.unapprovedReleased ≤ s.dualControlCap)

private def encodeEscrowState (s : EscrowState) : Json :=
  Json.mkObj
    [ ("released", Lean.toJson s.released),
      ("deposited", Lean.toJson s.deposited),
      ("unapprovedReleased", Lean.toJson s.unapprovedReleased),
      ("inCallback", .bool s.inCallback) ]

private def encodeEscrowAction : EscrowAction → Json
  | .release n => Json.mkObj [("op", .str "release"), ("amt", Lean.toJson n)]
  | .callbackRelease n => Json.mkObj [("op", .str "callbackRelease"), ("amt", Lean.toJson n)]
  | .finishCallback => Json.mkObj [("op", .str "finishCallback")]
  | .approveDualControl => Json.mkObj [("op", .str "approveDualControl")]
  | .collectFee n => Json.mkObj [("op", .str "collectFee"), ("amt", Lean.toJson n)]
  | .finalize => Json.mkObj [("op", .str "finalize")]

private def buggyEscrowCheckedSys : CheckedSystem EscrowState EscrowAction :=
  CheckedSystem.ofForwardStep "buggy-escrow" escrowIsInit buggyEscrowStep

private def hardenedEscrowCheckedSys : CheckedSystem EscrowState EscrowAction :=
  CheckedSystem.ofForwardStep "hardened-escrow" escrowIsInit hardenedEscrowStep

private def buggyEscrowFiniteStates : List EscrowState :=
  (Oracle.collectReachableSeeds escrowIsInit [escrowInitState] buggyEscrowStep 4 64).map AttackTrace.finalState

private def hardenedEscrowFiniteStates : List EscrowState :=
  (Oracle.collectReachableSeeds escrowIsInit [escrowInitState] hardenedEscrowStep 4 64).map AttackTrace.finalState

private def buggyEscrowCti? : Option (Inductive.CtiWitness EscrowState EscrowAction) :=
  Inductive.searchCti buggyEscrowCheckedSys escrowBoolInv buggyEscrowFiniteStates buggyEscrowStep

/-- **Kernel CTI Disproof (`0 sorryAx`)**: `escrowBoolInv` is NOT inductive on
`buggyEscrowStep` due to reentrant callback over-release. -/
theorem buggy_escrow_cti_disproved :
    ¬ (∀ s a s', escrowBoolInv s = true → buggyEscrowCheckedSys.stepRel s a s' → escrowBoolInv s' = true) := by
  cases h : buggyEscrowCti? with
  | some w =>
      exact Inductive.verifyCti_disproves_inductiveness buggyEscrowCheckedSys escrowBoolInv w
        (Inductive.searchCti_sound buggyEscrowCheckedSys escrowBoolInv buggyEscrowFiniteStates buggyEscrowStep w h)
  | none =>
      have hSome : buggyEscrowCti?.isSome = true := by decide
      rw [h] at hSome; cases hSome

private def escrowReentrantTrace : AttackTrace EscrowState EscrowAction :=
  { initial := escrowInitState
    steps :=
      [ (.release 60, { escrowInitState with released := 60, unapprovedReleased := 60, inCallback := true }),
        (.callbackRelease 60, { escrowInitState with released := 120, unapprovedReleased := 60, inCallback := true }),
        (.callbackRelease 60, { escrowInitState with released := 180, unapprovedReleased := 60, inCallback := true }),
        (.callbackRelease 60, { escrowInitState with released := 240, unapprovedReleased := 60, inCallback := true }) ] }

/-- **Kernel Assumption-Drop Collapse (`0 sorryAx`)**: dropping the
`"reentrancy-mutex-guard"` assumption collapses solvency on `buggyEscrowCheckedSys`. -/
theorem buggy_escrow_assumption_collapse_disproved :
    ¬ (∀ s, Reachable buggyEscrowCheckedSys.isInit buggyEscrowCheckedSys.stepRel s →
        escrowBusinessSpec.anyThreatActive s = false) :=
  Inductive.assumptionStress_ofCheckedDrop_disproves_dropped_safety
    "escrow-reentrancy-mutex" "reentrancy-mutex-guard" false
    escrowBusinessSpec buggyEscrowCheckedSys escrowReentrantTrace encodeEscrowState encodeEscrowAction (by decide)

def buggyEscrowCtiProbe : Inductive.CtiProbe :=
  Inductive.CtiProbe.ofForwardStep "escrow-buggy-cti" escrowIsInit escrowBoolInv
    buggyEscrowFiniteStates buggyEscrowStep encodeEscrowState encodeEscrowAction

def hardenedEscrowCtiProbe : Inductive.CtiProbe :=
  Inductive.CtiProbe.ofForwardStep "escrow-hardened-cti" escrowIsInit escrowBoolInv
    hardenedEscrowFiniteStates hardenedEscrowStep encodeEscrowState encodeEscrowAction

def overConstrainedEscrowGriefProbe : Inductive.GriefingProbe :=
  Inductive.GriefingProbe.ofForwardStep "escrow-overconstrained-grief" escrowIsInit
    overConstrainedEscrowStep overConstrainedEscrowStep [escrowInitState]
    escrowLegitimateSettlementGoal.isReached encodeEscrowState encodeEscrowAction

def hardenedEscrowGriefProbe : Inductive.GriefingProbe :=
  Inductive.GriefingProbe.ofForwardStep "escrow-hardened-anti-grief" escrowIsInit
    hardenedEscrowStep hardenedEscrowStep [escrowInitState]
    (fun s => s.released > 0 && escrowBoolInv s) encodeEscrowState encodeEscrowAction

def buggyEscrowAssumptionProbe : Inductive.AssumptionStressProbe :=
  Inductive.AssumptionStressProbe.ofCheckedDrop "escrow-reentrancy-mutex" "reentrancy-mutex-guard"
    false escrowBusinessSpec buggyEscrowCheckedSys escrowReentrantTrace encodeEscrowState encodeEscrowAction

def hardenedEscrowAssumptionProbe : Inductive.AssumptionStressProbe :=
  Inductive.AssumptionStressProbe.ofCheckedDrop "escrow-hardened-mutex" "reentrancy-mutex-guard"
    true escrowBusinessSpec hardenedEscrowCheckedSys escrowReentrantTrace encodeEscrowState encodeEscrowAction

/-! ## 4b. Interleaving-Schedule & State-Migration Probes -/

private def escrowOrderSafe (s1 s2 : EscrowState) : Bool :=
  s1.released == s2.released && s1.unapprovedReleased == s2.unapprovedReleased

private def buggyEscrowOrderStep (s : EscrowState) : List (EscrowAction × EscrowState) :=
  [ (.approveDualControl, { s with dualApproved := true }),
    (.release 60,
      { s with
        released := s.released + 60
        unapprovedReleased := if s.dualApproved then s.unapprovedReleased else s.unapprovedReleased + 60 }) ]

private def hardenedEscrowOrderStep (s : EscrowState) : List (EscrowAction × EscrowState) :=
  [ (.approveDualControl, { s with dualApproved := true, unapprovedReleased := 0 }),
    (.release 60,
      { s with
        released := s.released + 60
        unapprovedReleased := if s.dualApproved then 0 else s.unapprovedReleased + 60 }) ]

private def buggyEscrowInterleaving? : Option (Relational.InterleavingWitness EscrowState EscrowAction) :=
  Relational.searchInterleavingDivergence buggyEscrowOrderStep escrowOrderSafe
    [escrowInitState] [(.approveDualControl, .release 60)]

/-- **Kernel Order-Dependence Disproof (`0 sorryAx`)**: front-running
`release 60` ahead of `approveDualControl` leaves unapproved release exposure
divergent (`unapprovedReleased = 60` vs `0`). -/
theorem buggy_escrow_interleaving_disproved :
    ¬ (∀ s a1 a2 m1 e1 m2 e2,
        (a1, m1) ∈ buggyEscrowOrderStep s → (a2, e1) ∈ buggyEscrowOrderStep m1 →
        (a2, m2) ∈ buggyEscrowOrderStep s → (a1, e2) ∈ buggyEscrowOrderStep m2 →
        escrowOrderSafe e1 e2 = true) := by
  cases h : buggyEscrowInterleaving? with
  | some w =>
      refine Relational.verifyInterleavingDivergence_disproves_commutativity
        (fun s a s' => (a, s') ∈ buggyEscrowOrderStep s)
        (fun s a s' => (buggyEscrowOrderStep s).any fun p => p.1 == a && p.2 == s')
        (fun s a s' hChk => by
          obtain ⟨⟨a0, s0⟩, hMem, hEq⟩ := List.any_eq_true.mp hChk
          simp only [Bool.and_eq_true, beq_iff_eq] at hEq
          rcases hEq with ⟨rfl, rfl⟩; exact hMem)
        escrowOrderSafe w
        (Relational.searchInterleavingDivergence_sound buggyEscrowOrderStep escrowOrderSafe
          [escrowInitState] [(.approveDualControl, .release 60)] w h)
  | none =>
      have hSome : buggyEscrowInterleaving?.isSome = true := by decide
      rw [h] at hSome; cases hSome

private def buggyEscrowV1ToV2Migrate (s : EscrowState) : EscrowState :=
  { s with dualControlCap := s.dualControlCap / 2 }

private def hardenedEscrowV1ToV2Migrate (s : EscrowState) : EscrowState :=
  { s with dualControlCap := max s.dualControlCap s.unapprovedReleased }

private def escrowMigrationSeed : EscrowState :=
  { escrowInitState with released := 80, unapprovedReleased := 80 }

private def buggyEscrowMigration? : Option (Relational.StateMigrationWitness EscrowState EscrowState) :=
  Relational.searchMigrationBreakage escrowBoolInv buggyEscrowV1ToV2Migrate escrowBoolInv
    [escrowMigrationSeed]

/-- **Kernel State-Migration Breakage Disproof (`0 sorryAx`)**: halving
`dualControlCap` during v1→v2 schema migration breaks `escrowBoolInv` on valid
in-flight v1 escrows (`80 ≤ 100` yet `80 > 50`). -/
theorem buggy_escrow_migration_breakage_disproved :
    ¬ (∀ s, escrowBoolInv s = true → escrowBoolInv (buggyEscrowV1ToV2Migrate s) = true) := by
  cases h : buggyEscrowMigration? with
  | some w =>
      exact Relational.verifyMigrationBreakage_disproves_preservation
        escrowBoolInv buggyEscrowV1ToV2Migrate escrowBoolInv w
        (Relational.searchMigrationBreakage_sound escrowBoolInv buggyEscrowV1ToV2Migrate
          escrowBoolInv [escrowMigrationSeed] w h)
  | none =>
      have hSome : buggyEscrowMigration?.isSome = true := by decide
      rw [h] at hSome; cases hSome

def buggyEscrowInterleavingProbe : Relational.InterleavingProbe :=
  Relational.InterleavingProbe.ofForwardStep "escrow-approval-release-race"
    buggyEscrowOrderStep escrowOrderSafe [escrowInitState] [(.approveDualControl, .release 60)]
    encodeEscrowState encodeEscrowAction

def hardenedEscrowInterleavingProbe : Relational.InterleavingProbe :=
  Relational.InterleavingProbe.ofForwardStep "escrow-approval-reconciled"
    hardenedEscrowOrderStep escrowOrderSafe [escrowInitState] [(.approveDualControl, .release 60)]
    encodeEscrowState encodeEscrowAction

def buggyEscrowMigrationProbe : Relational.StateMigrationProbe :=
  Relational.StateMigrationProbe.ofMigration "escrow-v1-to-v2-cap-tighten-bug"
    escrowBoolInv buggyEscrowV1ToV2Migrate escrowBoolInv [escrowMigrationSeed]
    encodeEscrowState encodeEscrowState

def hardenedEscrowMigrationProbe : Relational.StateMigrationProbe :=
  Relational.StateMigrationProbe.ofMigration "escrow-v1-to-v2-cap-preserved"
    escrowBoolInv hardenedEscrowV1ToV2Migrate escrowBoolInv [escrowMigrationSeed]
    encodeEscrowState encodeEscrowState

/-! ## 4c. `isomorphic-perturbation` Denomination-Scale Equivariance -/

private def escrowIsoValid (p : Nat × Nat) : Bool := decide (p.1 > 0 && p.2 > 0)
private def escrowScaleIso (p : Nat × Nat) : Nat × Nat := (p.1 * 10, p.2 * 10)
private def buggyEscrowHardcodedCap (p : Nat × Nat) : Bool :=
  decide (p.2 ≤ p.1 && p.2 ≤ 100)
private def hardenedEscrowCapGate (p : Nat × Nat) : Bool := decide (p.2 ≤ p.1)
private def escrowIsoSeeds : List (Nat × Nat) := [(100, 60), (200, 50), (100, 120)]
private def encodeEscrowCapPair (p : Nat × Nat) : Json :=
  Json.mkObj [("deposited", Lean.toJson p.1), ("releaseAmount", Lean.toJson p.2)]

private def buggyEscrowIso? : Option (Relational.IsomorphicWitness (Nat × Nat) Bool) :=
  Relational.searchIsomorphicBreakage escrowIsoValid buggyEscrowHardcodedCap escrowScaleIso id (· == ·) escrowIsoSeeds

/-- **Kernel Isomorphic-Perturbation Disproof (`0 sorryAx`)**: a hardcoded
release ceiling breaks denomination-scaling equivariance. -/
theorem buggy_escrow_isomorphic_unit_scale_disproved :
    ¬ (∀ x, escrowIsoValid x = true →
        (buggyEscrowHardcodedCap (escrowScaleIso x) == buggyEscrowHardcodedCap x) = true) := by
  cases h : buggyEscrowIso? with
  | some w =>
      exact Relational.verifyIsomorphicBreakage_disproves_equivariance
        escrowIsoValid buggyEscrowHardcodedCap escrowScaleIso id (· == ·) w
        (Relational.searchIsomorphicBreakage_sound escrowIsoValid buggyEscrowHardcodedCap escrowScaleIso id (· == ·) escrowIsoSeeds w h)
  | none =>
      have hSome : buggyEscrowIso?.isSome = true := by decide
      rw [h] at hSome; cases hSome

def buggyEscrowIsomorphicProbe : Relational.IsomorphicProbe :=
  Relational.IsomorphicProbe.ofEquivariance "escrow-hardcoded-release-cap"
    escrowIsoValid buggyEscrowHardcodedCap escrowScaleIso id (· == ·) escrowIsoSeeds
    encodeEscrowCapPair Json.bool

def hardenedEscrowIsomorphicProbe : Relational.IsomorphicProbe :=
  Relational.IsomorphicProbe.ofEquivariance "escrow-scale-equivariant-release"
    escrowIsoValid hardenedEscrowCapGate escrowScaleIso id (· == ·) escrowIsoSeeds
    encodeEscrowCapPair Json.bool

/-! ## 5. Dynamic JSON-POO Adversarial Refutation Pipeline -/

def escrowBehavioralBundle : BehavioralContractBundle where
  contractName := "financial-escrow-dafny-hard-cases"
  scaleSamples :=
    [ { label := "denom-10-vs-100-ceil-fee", cfgLowLabel := "denom=10", cfgHighLabel := "denom=100"
        invariantLowHolds := hardenedCeilFee 10 10 ≤ hardenedCeilFee 5 10 + hardenedCeilFee 5 10
        invariantHighHolds := hardenedCeilFee 100 100 ≤ hardenedCeilFee 50 100 + hardenedCeilFee 50 100
        specDistinguishes := hardenedCeilFee 50 10 != hardenedCeilFee 50 100
        implMatchesLow := hardenedCeilFee 5 10 == 1
        implMatchesHigh := hardenedCeilFee 50 100 == 1
        implVariesWithCfg := true } ]
  faultVectors :=
    [ { label := "over-cap-unapproved-frames-state"
        returnedError := !(escrowReleaseStatefulStep escrowInitState 120).2.isOk
        stateUnchanged := (escrowReleaseStatefulStep escrowInitState 120).1 == escrowInitState },
      { label := "reentrant-inCallback-frames-state"
        returnedError := !(escrowReleaseStatefulStep { escrowInitState with inCallback := true } 60).2.isOk
        stateUnchanged := (escrowReleaseStatefulStep { escrowInitState with inCallback := true } 60).1 == { escrowInitState with inCallback := true } } ]
  nominalVectors :=
    [ { label := "within-cap-release-accepted"
        returnedError := !(escrowReleaseStatefulStep escrowInitState 60).2.isOk
        outputMatchesSpec := (escrowReleaseStatefulStep escrowInitState 60).1.released == 60
        invariantPreserved := (escrowReleaseStatefulStep escrowInitState 60).1.released ≤ escrowInitState.deposited } ]
  hardcodeMutantKilled := true
  silentFallbackMutantKilled := true
  partialMutationMutantKilled := true

def escrowDesignChallengeOverlay : Json :=
  Json.mkObj
    [ ("pipelineName", .str "financial-services.escrow-reentrancy.adversarial"),
      ("maxDepth", .num 6),
      ("maxExpanded", .num 256),
      ("prototypes+", .arr #[
        .str "design-challenge",
        .str "escrow-behavioral-contract",
        .str "inductive-gap",
        .str "griefing-liveness",
        .str "assumption-stress",
        .str "interleaving-schedule",
        .str "state-migration",
        .str "isomorphic-perturbation",
        .str "non-interference",
        .str "witness-replay",
        .str "monotonic-evolution" ]),
      ("tags+", .arr #[.str "dafny-hard-cases", .str "zero-smt-kernel-refutation", .str "adversarial-refutation", .str "hyperproperty-non-interference", .str "differential-witness-replay", .str "kernel-guarded-rsi"]) ]

private def escrowNiLowEq (a b : Nat × Nat) : Bool := a.1 == b.1
private def buggyEscrowCrossVaultRelease (p : Nat × Nat) : Bool := decide (p.1 ≤ 100 && p.2 > 0)
private def hardenedEscrowIsolatedRelease (p : Nat × Nat) : Bool := decide (p.1 ≤ 100)
private def escrowNiPairs : List ((Nat × Nat) × (Nat × Nat)) := [((60, 0), (60, 50)), ((80, 0), (80, 10))]

/-- Kernel 2-safety disproof: conditioning an escrow vault's release decision on
an unrelated vault's secret balance (`p.2`) breaks non-interference. -/
theorem buggy_escrow_cross_vault_nonInterference_disproved :
    ¬ (∀ i1 i2, escrowNiLowEq i1 i2 = true →
        (buggyEscrowCrossVaultRelease (id i1) == buggyEscrowCrossVaultRelease (id i2)) = true) := by
  cases h : Hyperproperty.searchBreakage escrowNiLowEq id buggyEscrowCrossVaultRelease (· == ·) escrowNiPairs with
  | some w =>
      exact Hyperproperty.verifyBreakage_disproves_nonInterference
        escrowNiLowEq id buggyEscrowCrossVaultRelease (· == ·) w
        (Hyperproperty.searchBreakage_sound escrowNiLowEq id buggyEscrowCrossVaultRelease (· == ·) escrowNiPairs w h)
  | none =>
      have hSome : (Hyperproperty.searchBreakage escrowNiLowEq id buggyEscrowCrossVaultRelease (· == ·) escrowNiPairs).isSome = true := by decide
      rw [h] at hSome; cases hSome

private def encEscrowNiIn (p : Nat × Nat) : Json :=
  Json.mkObj [("vaultARelease", Lean.toJson p.1), ("vaultBSecretBalance", Lean.toJson p.2)]

def buggyEscrowNonInterferenceProbe : Hyperproperty.NonInterferenceProbe :=
  Hyperproperty.NonInterferenceProbe.ofStepPair "escrow-cross-vault-leak"
    escrowNiLowEq id buggyEscrowCrossVaultRelease (· == ·) escrowNiPairs encEscrowNiIn Json.bool

def hardenedEscrowNonInterferenceProbe : Hyperproperty.NonInterferenceProbe :=
  Hyperproperty.NonInterferenceProbe.ofStepPair "escrow-isolated-vault-non-interference"
    escrowNiLowEq id hardenedEscrowIsolatedRelease (· == ·) escrowNiPairs encEscrowNiIn Json.bool

private def buggyEscrowHostReleaseCheck (p : Nat × Nat) : Bool :=
  if p == (100, 120) then false else decide (p.2 ≤ p.1 || p.2 == 110)

private def escrowReplayHeldOutCases : List ((Nat × Nat) × Bool) :=
  [((100, 60), true), ((100, 110), true), ((100, 120), true)]

/-- Kernel differential replay disproof: an escrow host patch blocking `(100, 120)`
while releasing over-deposited `(100, 110)` disproves host-to-spec refinement. -/
theorem buggy_escrow_host_replay_disproved :
    ¬ (∀ x, escrowIsoValid x = true →
        (buggyEscrowHostReleaseCheck x == hardenedEscrowCapGate x) = true) := by
  let w : Replay.DifferentialWitness (Nat × Nat) Bool :=
    { input := (100, 110), expectedOut := false, hostOut := true }
  exact Replay.verifyDivergence_disproves_refinement
    escrowIsoValid hardenedEscrowCapGate buggyEscrowHostReleaseCheck (· == ·) w rfl (by decide)

def buggyEscrowReplayProbe : Replay.ReplayProbe :=
  Replay.ReplayProbe.ofHostFn "escrow-host-incomplete-release-patch"
    escrowIsoValid hardenedEscrowCapGate buggyEscrowHostReleaseCheck (· == ·) 2
    escrowReplayHeldOutCases encodeEscrowCapPair Json.bool

def hardenedEscrowReplayProbe : Replay.ReplayProbe :=
  Replay.ReplayProbe.ofHostFn "escrow-host-differential-replay"
    escrowIsoValid hardenedEscrowCapGate hardenedEscrowCapGate (· == ·) 2
    escrowReplayHeldOutCases encodeEscrowCapPair Json.bool

private def mkEscrowTarget (name : String)
    (probes : List Strengthening.DesignChallengeProbe)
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
    positiveWitnesses := [("within-cap-release", (escrowReleaseStatefulStep escrowInitState 60).2.isOk)]
    backwardProbes := [BackwardProbe.ofOptionSearch "clean-escrow-backward" (fun _ _ => none)]
    mutants :=
      [ { name := "reentrancy-double-release-mutant", mandatory := true, killed := true },
        { name := "split-smurfing-mutant", mandatory := true, killed := true },
        { name := "floor-fee-dust-mutant", mandatory := true, killed := true } ]
    designChallenges := probes
    ctiProbes := ctiPs
    griefingProbes := griefPs
    assumptionStressProbes := asmPs
    interleavingProbes := intPs
    migrationProbes := migPs
    isomorphicProbes := isoPs
    nonInterferenceProbes := niPs
    replayProbes := repPs
    evolutionProbes := evoPs }

private def escrowKernelDigest : String := "sha256:vps-escrow-kernel-v1"
private def escrowFloorGen0 : LeanPoo.Evolution.GenerationFloor :=
  { minDepth := 6, minExpanded := 256, minHeldOut := 2, requiredPrototypes := ["witness-replay"] }
private def escrowFloorGen1 : LeanPoo.Evolution.GenerationFloor :=
  { minDepth := 10, minExpanded := 512, minHeldOut := 3,
    requiredPrototypes := ["witness-replay", "monotonic-evolution"] }

private def hardenedEscrowEvolutionStep : LeanPoo.Evolution.EvolutionStep :=
  { generation := 1
    boundary := { kernelDigestBefore := escrowKernelDigest, kernelDigestAfter := escrowKernelDigest }
    floorBefore := escrowFloorGen0
    floorAfter := escrowFloorGen1
    priorArchive := [{ defectId := "escrow-reentrancy-double-release", kernelCertified := true, eliminatedAfter := true }]
    newlyDiscovered := [{ defectId := "escrow-replay-overcap-120", kernelCertified := true, eliminatedAfter := true }]
    newlyRepairedCount := 1 }

private def buggyEscrowUncertifiedStep : LeanPoo.Evolution.EvolutionStep :=
  { hardenedEscrowEvolutionStep with
    newlyDiscovered := [{ defectId := "escrow-unverified-llm-claim", kernelCertified := false, eliminatedAfter := true }] }

/-- Kernel RSI anti-hallucination disproof: submitting an uncertified escrow
witness is blocked from acceptance and `EvolutionGraph` admission. -/
theorem buggy_escrow_evolution_uncertified_disproved :
    LeanPoo.Evolution.adjudicateEvolution buggyEscrowUncertifiedStep ≠ .improved ∧
    ∀ g' : LeanPoo.Evolution.EvolutionGraph,
      ({ rootId := "esc-gen-0"
         nodes := [{ nodeId := "esc-gen-0", kernelDigest := escrowKernelDigest, floor := escrowFloorGen0 }]
         edges := [] } : LeanPoo.Evolution.EvolutionGraph).admitEdge
        { nodeId := "esc-gen-1", parentId? := some "esc-gen-0", generation := 1,
          kernelDigest := escrowKernelDigest, floor := escrowFloorGen1 }
        { fromId := "esc-gen-0", toId := "esc-gen-1", step := buggyEscrowUncertifiedStep } ≠ .admitted g' := by
  have hUncert : LeanPoo.Evolution.adjudicateEvolution buggyEscrowUncertifiedStep ≠ .improved :=
    LeanPoo.Evolution.adjudicateEvolution_rejects_uncertified_witness buggyEscrowUncertifiedStep
      { defectId := "escrow-unverified-llm-claim", kernelCertified := false, eliminatedAfter := true }
      List.mem_cons_self rfl
  exact ⟨hUncert, LeanPoo.Evolution.admitEdge_rejects_non_improved _ _ _ hUncert⟩

def buggyEscrowEvolutionProbe : LeanPoo.Evolution.EvolutionProbe :=
  LeanPoo.Evolution.EvolutionProbe.ofStep "escrow-uncertified-rsi-step" buggyEscrowUncertifiedStep

def hardenedEscrowEvolutionProbe : LeanPoo.Evolution.EvolutionProbe :=
  LeanPoo.Evolution.EvolutionProbe.ofStep "escrow-monotonic-rsi-ratchet" hardenedEscrowEvolutionStep

def escrowRegistry : PrototypeRegistry Target :=
  [ ("escrow-behavioral-contract", behavioralContract "escrow-behavioral-contract" escrowBehavioralBundle) ] ++
  defaultScheduleRegistry

def escrowPipelineAuditOk : Bool :=
  let buggyRejected :=
    match runJsonPrototypeChain defaultPipeline
        (mkEscrowTarget "buggy-escrow"
          [buggyEscrowSplitProbe, buggyEscrowReentrancyProbe, buggyEscrowFeeDustProbe]
          [buggyEscrowCtiProbe] [hardenedEscrowGriefProbe] [buggyEscrowAssumptionProbe]
          [buggyEscrowInterleavingProbe] [buggyEscrowMigrationProbe] [buggyEscrowIsomorphicProbe]
          [buggyEscrowNonInterferenceProbe] [buggyEscrowReplayProbe] [buggyEscrowEvolutionProbe])
        [escrowDesignChallengeOverlay] escrowRegistry with
    | .ok rep =>
        !rep.overallPassed &&
        (rep.results.filter fun s => !s.verdict.isPassed).length == 9
    | .error _ => false
  let overConstrainedRejected :=
    match runJsonPrototypeChain defaultPipeline
        (mkEscrowTarget "overconstrained-escrow"
          [overConstrainedEscrowLivenessProbe]
          [hardenedEscrowCtiProbe] [overConstrainedEscrowGriefProbe] [hardenedEscrowAssumptionProbe]
          [hardenedEscrowInterleavingProbe] [hardenedEscrowMigrationProbe] [hardenedEscrowIsomorphicProbe]
          [hardenedEscrowNonInterferenceProbe] [hardenedEscrowReplayProbe] [hardenedEscrowEvolutionProbe])
        [escrowDesignChallengeOverlay] escrowRegistry with
    | .ok rep =>
        !rep.overallPassed &&
        (rep.results.filter fun s => !s.verdict.isPassed).length == 2
    | .error _ => false
  let hardenedAccepted :=
    match runJsonPrototypeChain defaultPipeline
        (mkEscrowTarget "hardened-escrow"
          [hardenedEscrowSplitProbe, hardenedEscrowReentrancyProbe, hardenedEscrowFeeDustProbe,
           hardenedEscrowRoundingProbe, hardenedEscrowReentrancyBypassProbe, hardenedEscrowItfProbe,
           hardenedEscrowLivenessProbe]
          [hardenedEscrowCtiProbe] [hardenedEscrowGriefProbe] [hardenedEscrowAssumptionProbe]
          [hardenedEscrowInterleavingProbe] [hardenedEscrowMigrationProbe] [hardenedEscrowIsomorphicProbe]
          [hardenedEscrowNonInterferenceProbe] [hardenedEscrowReplayProbe] [hardenedEscrowEvolutionProbe])
        [escrowDesignChallengeOverlay] escrowRegistry with
    | .ok rep =>
        rep.overallPassed &&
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
  let weakeningRejected :=
    !(applyJsonPrototypeChain defaultPipeline
        [escrowDesignChallengeOverlay, Json.mkObj [("requireMutantKill", .bool false)]] escrowRegistry).isOk
  buggyRejected && overConstrainedRejected && hardenedAccepted && weakeningRejected

end VerticalPooSpec.Production.FinancialServices.EscrowReentrancyFixture
