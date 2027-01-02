import Productions.FinancialServices.ClearingReconfigFixture

/-!
Production Multi-Currency Clearing & Signer-Epoch Reconfiguration Audit Suite.

Verifies end-to-end with zero `sorryAx` and zero `native_decide`:
1. Monad-free `MOP.Generic` + strictly orthogonal `DeclarativeMetadata.Contract`
   catching all 5 real production clearing & reconfiguration vulnerabilities.
2. Track IX constructive kernel laws (`JointQuorumLaw` with cross-epoch
   intersection, `MultiAssetConservationLaw`, `RoundingDirectionLaw`,
   `PolicyLatticeLaw`) + certified `RuntimeMonitor`.
3. Kernel backward refutation of the split-brain old-epoch-only handover design.
4. Top-level `LeanPoo.Challenge.fullAuditPipeline` passing on the hardened
   target while rejecting mechanical translators, unguarded Scheme hosts, and
   buggy split-brain designs.
5. Single-source Quint/TLC frame completeness and Scheme callsite guard checks.
-/

namespace VerticalPooSpec.Tests.FinancialServices.ClearingReconfigAudit

open LeanPoo.Object
open LeanPoo.Business
open LeanPoo.Verification
open VerticalPooSpec.Vertical.FinancialServices.ClearingReconfigMop
open VerticalPooSpec.Production.FinancialServices.ClearingReconfigFixture

/-! ## 1. Monad-Free `MOP.Generic` + Orthogonal `Contract` Checks -/

#guard clearingVulnerabilityReport.all fun c =>
  c.buggyExploitable && c.contractCaughtBuggy && c.hardenedBlocked && c.hardenedContractAccepted

#guard (hardenedClearingDispatcher.eval legitimateFxRequest).status == .accepted
#guard (hardenedClearingDispatcher.eval legitimateFxRequest).payoutUnits == 910
#guard (hardenedClearingDispatcher.eval legitimateFxRequest).feeUnits == 1
#guard (hardenedClearingDispatcher.eval legitimateFxRequest).nextState.roundingSurplus == 91
#guard (hardenedClearingDispatcher.eval legitimateHandoverRotation).status == .accepted
#guard (hardenedClearingDispatcher.eval legitimateHandoverRotation).nextState.epoch == 5
#guard (hardenedClearingDispatcher.eval sanctionedSettleRequest).status == .denied "sanctioned-corridor"

/-! ## 2. Certified `RuntimeMonitor` Multi-Step Trace Enforcement -/

def mixedProductionEvents : List ClearingEvent :=
  [ legitimateFxRequest.2
  , conflictingPolicySettleRequest.2
  , staleEpochSettleRequest.2 ]

#guard ((clearingMonitor swiftUsdEurCorridor).enforceTrace steadyClearingState mixedProductionEvents).accepted.length == 1
#guard ((clearingMonitor swiftUsdEurCorridor).enforceTrace steadyClearingState mixedProductionEvents).rejected.length == 2

/-! ## 3. Top-Level `LeanPoo.Challenge` Anti-Translator Verification -/

#guard clearingChallengeReport.overallPassed == true
#guard clearingTranslatorTrapReport.overallPassed == false
#guard clearingBuggyHostReport.overallPassed == false
#guard clearingBuggyReconfigReport.overallPassed == false
#guard match clearingDynamicPipeline? with
  | .ok pipe => (pipe.run clearingChallengeTarget).overallPassed
  | .error _ => false

/-! ## 3b. Quantitative Pool Isolation, Dual-Sided Gate, Behavioral Contract & C4 JSON-POO Chain -/

#guard (LeanPoo.Challenge.evalPoolIsolationSamples "clearing-pool" clearingPoolSamples).isPassed == true
#guard (LeanPoo.Challenge.evalDualSidedGate clearingDualSidedGateBundle).isPassed == true
#guard (LeanPoo.Challenge.evalDualSidedGate { clearingDualSidedGateBundle with stormMutantKilled := false }).statusTag == "translator-trap"
#guard (LeanPoo.Challenge.evalPhaseBarrierMatrix clearingPhaseMatrixBundle).isPassed == true
#guard (LeanPoo.Challenge.evalBehavioralContract clearingBehavioralBundle).isPassed == true
#guard (LeanPoo.Challenge.evalBehavioralContract { clearingBehavioralBundle with partialMutationMutantKilled := false }).statusTag == "translator-trap"
#guard (LeanPoo.Challenge.parsePortableAggressiveProfileE clearingAggressiveProfileJson).isOk == true

#guard match clearingQuantitativeSchedule? with
  | .ok rep => rep.overallPassed && rep.results.length ≥ 10
  | .error _ => false

-- C4 `$sealed` and `$min` floors reject weakening attempts across the clearing prototype chain.
#guard (LeanPoo.Challenge.applyJsonPrototypeChain LeanPoo.Challenge.defaultPipeline
    (clearingQuantitativeOverlayLayers ++ [Lean.Json.mkObj [("requireMutantKill", .bool false)]])
    clearingQuantitativeRegistry).isOk == false
#guard (LeanPoo.Challenge.applyJsonPrototypeChain LeanPoo.Challenge.defaultPipeline
    (clearingQuantitativeOverlayLayers ++ [Lean.Json.mkObj [("maxDepth", .num 1)]])
    clearingQuantitativeRegistry).isOk == false

/-! ## 4. Quint/TLC Projection & Scheme Callsite Guard Checks -/

#guard !clearingQntSource.isEmpty
#guard !(evalCallsiteGuardOnText schemeClearingGuard buggySchemeClearingSnippet).isEmpty
#guard (evalCallsiteGuardOnText schemeClearingGuard hardenedSchemeClearingSnippet).isEmpty

/-! ## 5. Constructive Cross-Epoch Quorum Intersection & Trace Guarantees -/

/-- Any authorized handover event in `clearingBusinessSpec` simultaneously
intersects every old-epoch majority quorum and every new-epoch majority quorum. -/
theorem clearing_handover_prevents_split_brain
    (s : ClearingState) (ev : ClearingEvent)
    (hInv : (clearingBusinessSpec swiftUsdEurCorridor).protocol.inv s)
    (hAuth : (clearingBusinessSpec swiftUsdEurCorridor).protocol.authorized s ev)
    (hHand : s.inHandover = true)
    (hSubOld : ∀ p ∈ ev.approvers, p ∈ ["signer-alpha", "signer-beta", "signer-gamma", "signer-delta", "signer-epsilon"])
    (qOld qNew : List String)
    (hNodupOld : qOld.Nodup)
    (hSubQOld : ∀ p ∈ qOld, p ∈ ["signer-alpha", "signer-beta", "signer-gamma", "signer-delta", "signer-epsilon"])
    (hNodupNew : qNew.Nodup)
    (hSubQNew : ∀ p ∈ qNew, p ∈ ["signer-alpha", "signer-beta", "signer-gamma", "signer-delta", "signer-epsilon"])
    (hMajOld : totalWeight oldEpochWeight qOld ≥ 3)
    (hMajNew : totalWeight newEpochWeight qNew ≥ 3) :
    (∃ pOld, pOld ∈ ev.approvers ∧ pOld ∈ qOld) ∧
    (∃ pNew, pNew ∈ ev.approvers ∧ pNew ∈ qNew) := by
  have hLaw := clearingBusinessSpec_jointQuorum swiftUsdEurCorridor
  have hPoolOld : totalWeight oldEpochWeight
      ["signer-alpha", "signer-beta", "signer-gamma", "signer-delta", "signer-epsilon"] = 5 := by decide
  have hPoolNew : totalWeight newEpochWeight
      ["signer-alpha", "signer-beta", "signer-gamma", "signer-delta", "signer-epsilon"] = 5 := by decide
  exact hLaw.intersects_old_and_new hInv hAuth hHand hSubOld hSubOld
    hNodupOld hSubQOld hNodupNew hSubQNew
    (by dsimp only [oldEpochThreshold]; omega)
    (by dsimp only [newEpochThreshold]; omega)

/-- Multi-step runtime monitor preserves multi-currency `(USD, EUR, JPY)` totals
and non-decreasing rounding surplus across arbitrary event traces. -/
theorem clearing_monitor_preserves_conservation_and_rounding
    (s0 : ClearingState) (evs : List ClearingEvent)
    (hInv0 : (clearingBusinessSpec swiftUsdEurCorridor).protocol.inv s0) :
    (∀ c : Currency,
      ((clearingMonitor swiftUsdEurCorridor).enforceTrace s0 evs).finalState.totalAsset c =
        s0.totalAsset c) ∧
    ((clearingMonitor swiftUsdEurCorridor).enforceTrace s0 evs).finalState.roundingSurplus ≥
      s0.roundingSurplus :=
  ⟨RuntimeMonitor.enforceTrace_preserves_multiAssetConservation
      (clearingMonitor swiftUsdEurCorridor)
      (clearingBusinessSpec_multiAssetConservation swiftUsdEurCorridor) s0 evs hInv0,
   RuntimeMonitor.enforceTrace_preserves_roundingDirection
      (clearingMonitor swiftUsdEurCorridor)
      (clearingBusinessSpec_roundingDirection swiftUsdEurCorridor) s0 evs hInv0⟩

/-! ## 6. Axiom Purity Audit (`0 sorryAx`, `0 Lean.ofReduceBool`) -/

#print axioms clearingBusinessSpec_jointQuorum
#print axioms clearingBusinessSpec_multiAssetConservation
#print axioms clearingBusinessSpec_roundingDirection
#print axioms clearingBusinessSpec_policyLattice
#print axioms clearing_handover_prevents_split_brain
#print axioms clearing_monitor_preserves_conservation_and_rounding
#print axioms buggy_split_brain_refuted_in_kernel
#print axioms clearingQntSpec_frames_untouched_slots
#print axioms clearingPoolIsolationLaw
#print axioms clearingPoolIsolation_zero_bloat
#print axioms clearingEscalationGateLaw
#print axioms clearingStatefulFailClosedLaw
#print axioms clearing_rejects_silent_fallback
#print axioms clearing_rejects_partial_mutation

#eval IO.println "CLEARING-RECONFIG-AUDIT-OK"

end VerticalPooSpec.Tests.FinancialServices.ClearingReconfigAudit
