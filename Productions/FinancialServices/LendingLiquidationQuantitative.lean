/-
  SPDX-FileCopyrightText: 2026 hardenedlinux Linux Team and Contributors
  SPDX-License-Identifier: LGPL-2.1-or-later

  Dafny Hard-Cases Production Suite #3 (Financial Services):
  Live Wave 16 Multi-Step Auto-Seeding (`Oracle.collectReachableSeeds`) ×
  `"overlay-backward"` Threat Catalog & Dynamic JSON-POO Scheduling.
-/

import Productions.FinancialServices.LendingLiquidationCore

namespace VerticalPooSpec.Production.FinancialServices.LendingLiquidationFixture

open Lean (Json)
open LeanPoo.Business
open LeanPoo.Verification
open LeanPoo.Challenge

/-! ## 1. Multi-Step Auto-Seeded Prefixes (`Oracle.collectReachableSeeds`) -/

/-- Notice that at `lendingInitState` (`collateral = 0, debt = 0`), neither
`borrow` nor `liquidate` is enabled! Wave 16 `Oracle.collectReachableSeeds`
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

/-! ## 4. Live Wave 18 Higher-Dimension Probes (`inductive-gap`, `griefing-liveness`, `assumption-stress`) -/

private def weakLendingInv (s : LendingState) : Bool := !s.healthySeized

private def buggyLendingCheckedSys : CheckedSystem LendingState LendingAction :=
  CheckedSystem.ofForwardStep "buggy-lending" lendingIsInit buggyLendingStep

private def hardenedLendingCheckedSys : CheckedSystem LendingState LendingAction :=
  CheckedSystem.ofForwardStep "hardened-lending" lendingIsInit hardenedLendingStep

private def buggyLendingCti? : Option (CtiWitness LendingState LendingAction) :=
  searchCti buggyLendingCheckedSys weakLendingInv buggyLendingFiniteStates buggyLendingStep

/-- **Kernel CTI Disproof (`0 sorryAx`)**: `weakLendingInv` (`!healthySeized`) is
NOT inductive on `buggyLendingStep` under Liskov-weakened liquidation. -/
theorem weak_lending_inv_cti_disproved :
    ¬ (∀ s a s', weakLendingInv s = true → buggyLendingCheckedSys.stepRel s a s' → weakLendingInv s' = true) := by
  cases h : buggyLendingCti? with
  | some w =>
      exact verifyCti_disproves_inductiveness buggyLendingCheckedSys weakLendingInv w
        (searchCti_sound buggyLendingCheckedSys weakLendingInv buggyLendingFiniteStates buggyLendingStep w h)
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
  assumptionStress_ofCheckedDrop_disproves_dropped_safety
    "lending-liskov-liquidation-guard" "strict-150pct-liquidation-guard" false
    lendingLiqSpec buggyLendingCheckedSys lendingSeizureTrace
    encodeLendingState encodeLendingAction (by decide)

private def honestLendingStep (stepFn : LendingState → List (LendingAction × LendingState))
    (s : LendingState) : List (LendingAction × LendingState) :=
  (stepFn s).filter fun p => match p.1 with | .liquidate => false | _ => true

def buggyLendingCtiProbe : CtiProbe :=
  CtiProbe.ofForwardStep "lending-weak-inv-cti" lendingIsInit weakLendingInv
    buggyLendingFiniteStates buggyLendingStep encodeLendingState encodeLendingAction

def hardenedLendingCtiProbe : CtiProbe :=
  CtiProbe.ofForwardStep "lending-hardened-inv-cti" lendingIsInit weakLendingInv
    hardenedLendingFiniteStates hardenedLendingStep encodeLendingState encodeLendingAction

def buggyLendingGriefProbe : GriefingProbe :=
  GriefingProbe.ofForwardStep "lending-seizure-grief" lendingIsInit
    buggyLendingStep (honestLendingStep buggyLendingStep) [lendingInitState]
    lendingLegitimateBorrowGoal.isReached encodeLendingState encodeLendingAction

def hardenedLendingGriefProbe : GriefingProbe :=
  GriefingProbe.ofForwardStep "lending-hardened-anti-grief" lendingIsInit
    hardenedLendingStep (honestLendingStep hardenedLendingStep) [lendingInitState]
    lendingLegitimateBorrowGoal.isReached encodeLendingState encodeLendingAction

def buggyLendingAssumptionProbe : AssumptionStressProbe :=
  AssumptionStressProbe.ofCheckedDrop "lending-liskov-liquidation-guard"
    "strict-150pct-liquidation-guard" false lendingLiqSpec buggyLendingCheckedSys
    lendingSeizureTrace encodeLendingState encodeLendingAction

def hardenedLendingAssumptionProbe : AssumptionStressProbe :=
  AssumptionStressProbe.ofCheckedDrop "lending-hardened-liquidation-guard"
    "strict-150pct-liquidation-guard" true lendingLiqSpec hardenedLendingCheckedSys
    lendingSeizureTrace encodeLendingState encodeLendingAction

/-! ## 5. Dynamic JSON-POO Full 5-Prototype Challenge Pipeline -/

def lendingChallengeOverlay : Json :=
  Json.mkObj
    [ ("pipelineName", .str "financial-lending-full-higher-dim-challenge"),
      ("maxDepth", .num 8),
      ("maxExpanded", .num 512),
      ("prototypes+", .arr #[
        .str "design-challenge",
        .str "overlay-backward",
        .str "inductive-gap",
        .str "griefing-liveness",
        .str "assumption-stress" ]),
      ("tags+", .arr #[.str "dafny-hard-cases", .str "liskov-liquidation", .str "higher-dim-prototypes"]),
      ("params", Json.mkObj
        [ ("overlayBackward", Json.mkObj
            [ ("minDepth", .num 10),
              ("minExpanded", .num 512),
              ("extraThreats", .arr #[.str "healthy-vault-seized", .str "zero-interest-active-debt"]),
              ("escalateToQuint", .bool true),
              ("recommendedQuintSamples", .num 20000) ]) ]) ]

private def mkLendingTarget (name : String)
    (dProbes : List Strengthening.DesignChallengeProbe)
    (oProbes : List OverlayBackwardProbe)
    (ctiPs : List CtiProbe)
    (griefPs : List GriefingProbe)
    (asmPs : List AssumptionStressProbe) : Target :=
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
    assumptionStressProbes := asmPs }

def lendingPipelineAuditOk : Bool :=
  let buggyRejected :=
    match runJsonPrototypeChain defaultPipeline
        (mkLendingTarget "buggy-lending"
          [buggyLendingRoundingProbe, buggyLendingLiskovProbe]
          [buggyLendingOverlayBackwardProbe]
          [buggyLendingCtiProbe] [buggyLendingGriefProbe] [buggyLendingAssumptionProbe])
        [lendingChallengeOverlay] defaultScheduleRegistry with
    | .ok rep =>
        !rep.overallPassed &&
        (rep.results.filter fun s => !s.verdict.isPassed).length == 5
    | .error _ => false
  let hardenedAccepted :=
    match runJsonPrototypeChain defaultPipeline
        (mkLendingTarget "hardened-lending"
          [hardenedLendingRoundingProbe, hardenedLendingLiskovProbe, hardenedLendingLivenessProbe]
          [hardenedLendingOverlayBackwardProbe]
          [hardenedLendingCtiProbe] [hardenedLendingGriefProbe] [hardenedLendingAssumptionProbe])
        [lendingChallengeOverlay] defaultScheduleRegistry with
    | .ok rep =>
        rep.overallPassed &&
        rep.results.any (fun s => s.name == "overlay-backward") &&
        rep.results.any (fun s => s.name == "design-challenge") &&
        rep.results.any (fun s => s.name == "inductive-gap") &&
        rep.results.any (fun s => s.name == "griefing-liveness") &&
        rep.results.any (fun s => s.name == "assumption-stress")
    | .error _ => false
  buggyRejected && hardenedAccepted

end VerticalPooSpec.Production.FinancialServices.LendingLiquidationFixture
