/-
  SPDX-FileCopyrightText: 2026 hardenedlinux Linux Team and Contributors
  SPDX-License-Identifier: LGPL-2.1-or-later

  Dafny Hard-Cases Production Suite #2 (Financial Services):
  Live Wave 15 `rounding_law` / `reentrancy_law` Design-Challenge Probes,
  Stateful Fail-Closed Laws & Dynamic JSON-POO Scheduling.
-/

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

/-! ## 2. Live Wave 16 Multi-Step Auto-Seeding, `DesignChallengeProbe` & `OverlayBackwardProbe` -/

/-- Wave 16 multi-step auto-seeded reachable prefixes (`Oracle.collectReachableSeeds`). -/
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

/-! ## 4. Live Wave 18 Higher-Dimension Probes (`inductive-gap`, `griefing-liveness`, `assumption-stress`) -/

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

private def buggyAmmCti? : Option (CtiWitness AmmState AmmAction) :=
  searchCti buggyAmmCheckedSys ammConservationBoolInv ammBuggyFiniteStates buggyAmmStep

/-- **Kernel CTI Disproof (`0 sorryAx`)**: `ammConservationBoolInv` is NOT
inductive on `buggyAmmStep` (self-transfer aliasing / ceil-swap breaks `k`). -/
theorem buggy_amm_cti_disproved :
    ¬ (∀ s a s', ammConservationBoolInv s = true → buggyAmmCheckedSys.stepRel s a s' → ammConservationBoolInv s' = true) := by
  cases h : buggyAmmCti? with
  | some w =>
      exact verifyCti_disproves_inductiveness buggyAmmCheckedSys ammConservationBoolInv w
        (searchCti_sound buggyAmmCheckedSys ammConservationBoolInv ammBuggyFiniteStates buggyAmmStep w h)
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
  assumptionStress_ofCheckedDrop_disproves_dropped_safety
    "amm-self-transfer-aliasing" "distinct-transfer-accounts" false
    ammBusinessSpec buggyAmmCheckedSys ammAliasTrace encodeAmmState encodeAmmAction (by decide)

def buggyAmmCtiProbe : CtiProbe :=
  CtiProbe.ofForwardStep "amm-buggy-cti" ammIsInit ammConservationBoolInv
    ammBuggyFiniteStates buggyAmmStep encodeAmmState encodeAmmAction

def hardenedAmmCtiProbe : CtiProbe :=
  CtiProbe.ofForwardStep "amm-hardened-cti" ammIsInit ammConservationBoolInv
    ammHardenedFiniteStates hardenedAmmStep encodeAmmState encodeAmmAction

def hardenedAmmGriefProbe : GriefingProbe :=
  GriefingProbe.ofForwardStep "amm-hardened-anti-grief" ammIsInit
    hardenedAmmStep hardenedAmmStep [ammInitState]
    (fun s => s.userOutX > 0 && ammConservationBoolInv s) encodeAmmState encodeAmmAction

def buggyAmmAssumptionProbe : AssumptionStressProbe :=
  AssumptionStressProbe.ofCheckedDrop "amm-self-transfer-aliasing" "distinct-transfer-accounts"
    false ammBusinessSpec buggyAmmCheckedSys ammAliasTrace encodeAmmState encodeAmmAction

def hardenedAmmAssumptionProbe : AssumptionStressProbe :=
  AssumptionStressProbe.ofCheckedDrop "amm-hardened-aliasing-guard" "distinct-transfer-accounts"
    true ammBusinessSpec hardenedAmmCheckedSys ammAliasTrace encodeAmmState encodeAmmAction

/-! ## 5. Dynamic JSON-POO Full 5-Prototype Challenge Pipeline -/

def ammDesignChallengeOverlay : Json :=
  Json.mkObj
    [ ("pipelineName", .str "financial-amm-full-higher-dim-challenge"),
      ("maxDepth", .num 6),
      ("maxExpanded", .num 256),
      ("prototypes+", .arr #[
        .str "design-challenge",
        .str "overlay-backward",
        .str "inductive-gap",
        .str "griefing-liveness",
        .str "assumption-stress" ]),
      ("tags+", .arr #[.str "dafny-hard-cases", .str "nonlinear-amm-zero-smt", .str "higher-dim-prototypes"]),
      ("params", Json.mkObj
        [ ("overlayBackward", Json.mkObj
            [ ("minDepth", .num 14),
              ("minExpanded", .num 512),
              ("extraThreats", .arr #[.str "reserve-x-low-watermark"]),
              ("escalateToQuint", .bool true) ]) ]) ]

private def mkAmmTarget (name : String)
    (probes : List Strengthening.DesignChallengeProbe)
    (oProbes : List OverlayBackwardProbe)
    (ctiPs : List CtiProbe)
    (griefPs : List GriefingProbe)
    (asmPs : List AssumptionStressProbe) : Target :=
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
    assumptionStressProbes := asmPs }

def ammPipelineAuditOk : Bool :=
  let buggyRejected :=
    match runJsonPrototypeChain defaultPipeline
        (mkAmmTarget "buggy-amm"
          [buggyAmmRoundingProbe, buggyAmmAliasingProbe] [buggyAmmOverlayBackwardProbe]
          [buggyAmmCtiProbe] [hardenedAmmGriefProbe] [buggyAmmAssumptionProbe])
        [ammDesignChallengeOverlay] defaultScheduleRegistry with
    | .ok rep =>
        !rep.overallPassed &&
        (rep.results.filter fun s => !s.verdict.isPassed).length == 4
    | .error _ => false
  let hardenedAccepted :=
    match runJsonPrototypeChain defaultPipeline
        (mkAmmTarget "hardened-amm"
          [hardenedAmmRoundingProbe, hardenedAmmAliasingProbe, hardenedAmmLivenessProbe]
          [hardenedAmmOverlayBackwardProbe]
          [hardenedAmmCtiProbe] [hardenedAmmGriefProbe] [hardenedAmmAssumptionProbe])
        [ammDesignChallengeOverlay] defaultScheduleRegistry with
    | .ok rep =>
        rep.overallPassed &&
        rep.results.any (fun s => s.name == "design-challenge") &&
        rep.results.any (fun s => s.name == "overlay-backward") &&
        rep.results.any (fun s => s.name == "inductive-gap") &&
        rep.results.any (fun s => s.name == "griefing-liveness") &&
        rep.results.any (fun s => s.name == "assumption-stress")
    | .error _ => false
  buggyRejected && hardenedAccepted

end VerticalPooSpec.Production.FinancialServices.AmmConservationFixture
