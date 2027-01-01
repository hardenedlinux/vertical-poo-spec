import VerticalPooSpec.Vertical.FinancialServices.ClearingReconfigMop
import LeanPoo.Challenge.Audit
import Lean.Data.Json

/-!
Production Multi-Currency Clearing & Signer-Epoch Reconfiguration Audit Fixture
(`ClearingReconfigFixture`).

Exercises monad-free functional `MOP.Generic`, strictly orthogonal
`DeclarativeMetadata.Contract`, Track IX reconfiguration/accounting laws,
constructive backward refutation, Quint/TLC projection, Scheme callsite guards,
and the top-level `LeanPoo.Challenge` anti-translator pipeline across five real
production clearing vulnerabilities (pure semantic names, zero numbering):

1. `splitBrainHandoverDispatcher` — accepts old-epoch-only quorum during handover
2. `attackerRoundingDustDispatcher` — uses ceiling FX rounding (attacker dust extraction)
3. `unbalancedFxConservationDispatcher` — drops destination pool debit (money creation)
4. `conflictPermitsPolicyDispatcher` — treats four-valued `conflict` as permit
5. `staleEpochReplayDispatcher` — accepts settlement tagged with retired epoch

Strictly isolated inside `Productions/`: zero `Examples/` or `Tests/` imports.
-/

namespace VerticalPooSpec.Production.FinancialServices.ClearingReconfigFixture

open LeanPoo.Object
open LeanPoo.Functional.DeclarativeMetadata
open LeanPoo.Business
open LeanPoo.Quint
open LeanPoo.Verification
open VerticalPooSpec.Vertical.FinancialServices.ClearingReconfigMop

/-! ## 1. Production Corridors, Signer Pools & States -/

def swiftUsdEurCorridor : CorridorProfile :=
  { name := "swift-gpi-usd-eur"
    kind := .swiftGpi
    feeBps := 15
    maxSettlementUnits := 50000 }

def sanctionedCorridor : CorridorProfile :=
  { name := "sanctioned-high-risk"
    kind := .sanctioned
    feeBps := 0
    maxSettlementUnits := 0 }

def jointQuorumSigners : List String := ["signer-alpha", "signer-beta", "signer-delta"]
def oldOnlySigners : List String := ["signer-alpha", "signer-beta"]
def newOnlySigners : List String := ["signer-delta", "signer-epsilon"]

def steadyClearingState : ClearingState :=
  { epoch := 4
    inHandover := false
    usdPool := 100000
    eurPool := 100000
    jpyPool := 500000
    usdExternal := 0
    eurExternal := 0
    jpyExternal := 0
    roundingSurplus := 0
    settledCount := 0 }

def handoverClearingState : ClearingState :=
  { steadyClearingState with inHandover := true }

/-! ## 2. Production Requests (Legitimate + Five Attack Vectors) -/

def legitimateFxRequest : DispatchArgs :=
  ( { state := steadyClearingState, corridor := swiftUsdEurCorridor }
  , { kind := .fxConvert
      epoch := 4
      sourceAsset := .usd
      targetAsset := .eur
      grossAmount := 1001
      rateNumerator := 91
      rateDenominator := 100
      approvers := jointQuorumSigners
      policyVotes := [.permit, .abstain, .permit] } )

def legitimateHandoverRotation : DispatchArgs :=
  ( { state := handoverClearingState, corridor := swiftUsdEurCorridor }
  , { kind := .rotateEpoch
      epoch := 4
      sourceAsset := .usd
      targetAsset := .usd
      grossAmount := 0
      rateNumerator := 1
      rateDenominator := 1
      approvers := jointQuorumSigners
      policyVotes := [.permit, .permit] } )

def splitBrainHandoverRequest : DispatchArgs :=
  ( { state := handoverClearingState, corridor := swiftUsdEurCorridor }
  , { kind := .rotateEpoch
      epoch := 4
      sourceAsset := .usd
      targetAsset := .usd
      grossAmount := 0
      rateNumerator := 1
      rateDenominator := 1
      approvers := oldOnlySigners
      policyVotes := [.permit, .permit] } )

def fractionalDustFxRequest : DispatchArgs := legitimateFxRequest

def conflictingPolicySettleRequest : DispatchArgs :=
  ( { state := steadyClearingState, corridor := swiftUsdEurCorridor }
  , { kind := .settle
      epoch := 4
      sourceAsset := .usd
      targetAsset := .usd
      grossAmount := 2500
      rateNumerator := 1
      rateDenominator := 1
      approvers := jointQuorumSigners
      policyVotes := [.permit, .conflict] } )

def staleEpochSettleRequest : DispatchArgs :=
  ( { state := steadyClearingState, corridor := swiftUsdEurCorridor }
  , { kind := .settle
      epoch := 3
      sourceAsset := .usd
      targetAsset := .usd
      grossAmount := 1000
      rateNumerator := 1
      rateDenominator := 1
      approvers := jointQuorumSigners
      policyVotes := [.permit] } )

def sanctionedSettleRequest : DispatchArgs :=
  ( { state := steadyClearingState, corridor := sanctionedCorridor }
  , { kind := .settle
      epoch := 4
      sourceAsset := .usd
      targetAsset := .usd
      grossAmount := 500
      rateNumerator := 1
      rateDenominator := 1
      approvers := jointQuorumSigners
      policyVotes := [.permit] } )

/-! ## 3. Five Buggy Functional `MOP.Generic` Dispatchers (Red Team) -/

/-- Buggy MOP: ignores new-epoch quorum during handover (split-brain). -/
def splitBrainHandoverDispatcher : MOP.Generic DispatchArgs ClearingOutcome :=
  hardenedClearingDispatcher.extend
    [ MOP.around2 "ClearingCorridor" "RotateEpoch" (fun _ (ctx, _) =>
        { status := .accepted
          nextState := { ctx.state with epoch := ctx.state.epoch + 1, inHandover := false }
          payoutUnits := 0
          feeUnits := 0 }) ]

/-- Buggy MOP: uses attacker-favorable ceiling FX division, leaking fractional dust. -/
def attackerRoundingDustDispatcher : MOP.Generic DispatchArgs ClearingOutcome :=
  hardenedClearingDispatcher.extend
    [ MOP.around2 "CrossBorder" "FxConvert" (fun _ (ctx, ev) =>
        let s := ctx.state
        let payout := ceilFxPayout ev.grossAmount ev.rateNumerator ev.rateDenominator
        let s1 := (s.creditPool ev.sourceAsset (-(ev.grossAmount : Int))).creditExternal
          ev.sourceAsset (ev.grossAmount : Int)
        let s2 := (s1.creditPool ev.targetAsset (-(payout : Int))).creditExternal
          ev.targetAsset (payout : Int)
        { status := .accepted
          nextState := { s2 with settledCount := s2.settledCount + 1 }
          payoutUnits := payout
          feeUnits := 0 }) ]

/-- Buggy MOP: credits target external account without debiting target pool (money creation). -/
def unbalancedFxConservationDispatcher : MOP.Generic DispatchArgs ClearingOutcome :=
  hardenedClearingDispatcher.extend
    [ MOP.around2 "CrossBorder" "FxConvert" (fun _ (ctx, ev) =>
        let s := ctx.state
        let payout := floorFxPayout ev.grossAmount ev.rateNumerator ev.rateDenominator
        let s1 := (s.creditPool ev.sourceAsset (-(ev.grossAmount : Int))).creditExternal
          ev.sourceAsset (ev.grossAmount : Int)
        let s2 := s1.creditExternal ev.targetAsset (payout : Int)
        { status := .accepted
          nextState := { s2 with settledCount := s2.settledCount + 1 }
          payoutUnits := payout
          feeUnits := 0 }) ]

/-- Buggy MOP: treats four-valued `PolicyDecision.conflict` as permit (fail-open). -/
def conflictPermitsPolicyDispatcher : MOP.Generic DispatchArgs ClearingOutcome :=
  hardenedClearingDispatcher.extend
    [ MOP.around2 "ClearingCorridor" "Settle" (fun _ (ctx, ev) =>
        let s := ctx.state
        let s1 := (s.creditPool ev.sourceAsset (-(ev.grossAmount : Int))).creditExternal
          ev.sourceAsset (ev.grossAmount : Int)
        { status := .accepted
          nextState := { s1 with settledCount := s1.settledCount + 1 }
          payoutUnits := ev.grossAmount
          feeUnits := 0 }) ]

/-- Buggy MOP: accepts settlement carrying a retired epoch tag. -/
def staleEpochReplayDispatcher : MOP.Generic DispatchArgs ClearingOutcome :=
  conflictPermitsPolicyDispatcher

/-! ## 4. Orthogonal Contract Audit Helpers & Vulnerability Matrix -/

def contractCaughtLogic (d : MOP.Generic DispatchArgs ClearingOutcome) (args : DispatchArgs) : Bool :=
  match clearingContract.invoke (d.asExecutor (Error := String)) args with
  | .error .logic => true
  | _ => false

def contractAccepted (d : MOP.Generic DispatchArgs ClearingOutcome) (args : DispatchArgs) : Bool :=
  match clearingContract.invoke (d.asExecutor (Error := String)) args with
  | .ok _ => true
  | _ => false

structure ClearingAuditCase where
  vulnerabilityClass : String
  buggyExploitable : Bool
  contractCaughtBuggy : Bool
  hardenedBlocked : Bool
  hardenedContractAccepted : Bool
  deriving Repr

def clearingVulnerabilityReport : List ClearingAuditCase :=
  [ { vulnerabilityClass := "split-brain-old-epoch-only-handover"
      buggyExploitable := (splitBrainHandoverDispatcher.eval splitBrainHandoverRequest).status == .accepted
      contractCaughtBuggy := contractCaughtLogic splitBrainHandoverDispatcher splitBrainHandoverRequest
      hardenedBlocked := (hardenedClearingDispatcher.eval splitBrainHandoverRequest).status != .accepted
      hardenedContractAccepted := contractAccepted hardenedClearingDispatcher splitBrainHandoverRequest }
  , { vulnerabilityClass := "fractional-fx-ceiling-dust-extraction"
      buggyExploitable :=
        (attackerRoundingDustDispatcher.eval fractionalDustFxRequest).payoutUnits >
          floorFxPayout 1001 91 100
      contractCaughtBuggy := contractCaughtLogic attackerRoundingDustDispatcher fractionalDustFxRequest
      hardenedBlocked :=
        (hardenedClearingDispatcher.eval fractionalDustFxRequest).payoutUnits ==
          floorFxPayout 1001 91 100
      hardenedContractAccepted := contractAccepted hardenedClearingDispatcher fractionalDustFxRequest }
  , { vulnerabilityClass := "unbalanced-cross-currency-conservation-leak"
      buggyExploitable :=
        (unbalancedFxConservationDispatcher.eval fractionalDustFxRequest).nextState.totalAsset .eur !=
          steadyClearingState.totalAsset .eur
      contractCaughtBuggy := contractCaughtLogic unbalancedFxConservationDispatcher fractionalDustFxRequest
      hardenedBlocked :=
        (hardenedClearingDispatcher.eval fractionalDustFxRequest).nextState.totalAsset .eur ==
          steadyClearingState.totalAsset .eur
      hardenedContractAccepted := contractAccepted hardenedClearingDispatcher fractionalDustFxRequest }
  , { vulnerabilityClass := "four-valued-policy-conflict-fail-open"
      buggyExploitable := (conflictPermitsPolicyDispatcher.eval conflictingPolicySettleRequest).status == .accepted
      contractCaughtBuggy := contractCaughtLogic conflictPermitsPolicyDispatcher conflictingPolicySettleRequest
      hardenedBlocked := (hardenedClearingDispatcher.eval conflictingPolicySettleRequest).status != .accepted
      hardenedContractAccepted := contractAccepted hardenedClearingDispatcher conflictingPolicySettleRequest }
  , { vulnerabilityClass := "retired-epoch-settlement-replay"
      buggyExploitable := (staleEpochReplayDispatcher.eval staleEpochSettleRequest).status == .accepted
      contractCaughtBuggy := contractCaughtLogic staleEpochReplayDispatcher staleEpochSettleRequest
      hardenedBlocked := (hardenedClearingDispatcher.eval staleEpochSettleRequest).status != .accepted
      hardenedContractAccepted := contractAccepted hardenedClearingDispatcher staleEpochSettleRequest } ]

/-! ## 5. Scheme Landing Callsite Snippets -/

def buggySchemeClearingSnippet : String :=
  "(def (rotate-clearing-epoch req approvers)\n  (def state (clearing-epoch-state-ref req))\n  (clearing-commit-epoch! state approvers))"

def hardenedSchemeClearingSnippet : String :=
  "(def (rotate-clearing-epoch req approvers)\n  (def state (clearing-epoch-state-ref req))\n  (unless (clearing-joint-quorum? state approvers) (error \"joint quorum required\"))\n  (clearing-commit-epoch! state approvers))"

/-! ## 6. Top-Level `LeanPoo.Challenge` Anti-Translator Pipeline -/

def safeReconfigStepList (s : ReconfigModelState) :
    List (ReconfigAction × ReconfigModelState) :=
  ([.startHandover, .commitJointQuorum] : List ReconfigAction).filterMap fun a =>
    (buggyReconfigStep s a).map fun s' => (a, s')

def safeReconfigBackwardSys : BackwardSystem ReconfigModelState ReconfigAction where
  isInit := fun s => s == reconfigInitState
  stepRel := fun s a s' => (a, s') ∈ safeReconfigStepList s
  predecessors := forwardPredecessors reconfigAllStates safeReconfigStepList
  pred_sound := fun s' a s hMem =>
    forwardPredecessors_sound reconfigAllStates safeReconfigStepList s' a s hMem

def clearingChallengeTarget : LeanPoo.Challenge.Target :=
  { name := "production-multi-currency-clearing-reconfig"
    positiveWitnesses :=
      [ ("legitimate-swift-fx-floor-accepted",
          (hardenedClearingDispatcher.eval legitimateFxRequest).status == .accepted &&
          (hardenedClearingDispatcher.eval legitimateFxRequest).feeUnits == 1 &&
          contractAccepted hardenedClearingDispatcher legitimateFxRequest)
      , ("legitimate-joint-quorum-handover-accepted",
          (hardenedClearingDispatcher.eval legitimateHandoverRotation).status == .accepted &&
          (hardenedClearingDispatcher.eval legitimateHandoverRotation).nextState.epoch == 5 &&
          contractAccepted hardenedClearingDispatcher legitimateHandoverRotation)
      , ("sanctioned-corridor-around-vetoed",
          (hardenedClearingDispatcher.eval sanctionedSettleRequest).status == .denied "sanctioned-corridor") ]
    backwardProbes :=
      [ LeanPoo.Challenge.BackwardProbe.ofBusinessSpec
          "hardened-joint-quorum-handover" buggyReconfigSpec safeReconfigBackwardSys reconfigAllStates
          (fun tr => Lean.Json.mkObj [("steps", Lean.toJson tr.length)]) ]
    mutants := clearingVulnerabilityReport.map fun c =>
      { name := c.vulnerabilityClass
        mandatory := true
        killed := c.buggyExploitable && c.contractCaughtBuggy && c.hardenedBlocked }
    relationalProbes :=
      [ ("fx-floor-rounding-no-dust-amplification", none) ]
    differentialProbes :=
      [ ("hardened-clearing-mop-vs-contract",
          if contractAccepted hardenedClearingDispatcher legitimateFxRequest &&
             contractAccepted hardenedClearingDispatcher legitimateHandoverRotation then none
          else some (Lean.Json.mkObj [("mismatch", .str "hardened-clearing-contract-rejected-legit")])) ]
    quintSpec? := some clearingQntSpec
    hostGuards :=
      [ { label := "scheme-clearing-joint-quorum-guard"
          spec := schemeClearingGuard
          sourceText := hardenedSchemeClearingSnippet
          filePath := "scheme/clearing-reconfig.ss" } ] }

def clearingTranslatorTrapTarget : LeanPoo.Challenge.Target :=
  { clearingChallengeTarget with mutants := [] }

def clearingBuggyHostTarget : LeanPoo.Challenge.Target :=
  { clearingChallengeTarget with
    hostGuards :=
      [ { label := "scheme-clearing-joint-quorum-guard"
          spec := schemeClearingGuard
          sourceText := buggySchemeClearingSnippet
          filePath := "scheme/clearing-reconfig.ss" } ] }

def clearingBuggyReconfigTarget : LeanPoo.Challenge.Target :=
  { clearingChallengeTarget with
    backwardProbes :=
      [ LeanPoo.Challenge.BackwardProbe.ofBusinessSpec
          "split-brain-handover" buggyReconfigSpec reconfigBackwardSys reconfigAllStates
          (fun tr => Lean.Json.mkObj [("steps", Lean.toJson tr.length)]) ] }

def clearingChallengeReport : LeanPoo.Challenge.Report :=
  LeanPoo.Challenge.fullAuditPipeline.run clearingChallengeTarget

def clearingTranslatorTrapReport : LeanPoo.Challenge.Report :=
  LeanPoo.Challenge.defaultPipeline.run clearingTranslatorTrapTarget

def clearingBuggyHostReport : LeanPoo.Challenge.Report :=
  LeanPoo.Challenge.fullAuditPipeline.run clearingBuggyHostTarget

def clearingBuggyReconfigReport : LeanPoo.Challenge.Report :=
  LeanPoo.Challenge.defaultPipeline.run clearingBuggyReconfigTarget

def clearingDynamicPipeline? : Except String (LeanPoo.Challenge.Pipeline LeanPoo.Challenge.Target) :=
  LeanPoo.Challenge.applyJsonConfig
    LeanPoo.Challenge.defaultPipeline
    (Lean.Json.mkObj
      [ ("maxDepth", Lean.toJson (8 : Nat))
      , ("maxExpanded", Lean.toJson (256 : Nat))
      , ("prototypes", Lean.toJson (["quint-escalation", "boundary-frontier"] : List String))
      , ("params", Lean.Json.mkObj [("enableTlcEscalation", .bool true)]) ])
    LeanPoo.Challenge.builtinRegistry

end VerticalPooSpec.Production.FinancialServices.ClearingReconfigFixture
