/-
  SPDX-FileCopyrightText: 2026 hardenedlinux and Contributors
  SPDX-License-Identifier: Apache-2.0

  Executable & Kernel Axiom Audit Suite for Zero-Trust Supply-Chain Artifact
  Provenance (`Tests.SupplyChain.ArtifactProvenanceAudit`).
-/

import Productions.SupplyChain.ArtifactProvenanceFixture

namespace Tests.SupplyChain.ArtifactProvenanceAudit

open LeanPoo.Business
open LeanPoo.Challenge
open LeanPoo.Quint.Scheduler
open VerticalPooSpec.SupplyChain.ArtifactProvenanceMop
open Productions.SupplyChain.ArtifactProvenanceFixture

/-! ## 1. Pure MOP, Orthogonal Contract & RuntimeMonitor Checks -/

#guard releaseAdmissionGate.eval compliantReleaseReq == true
#guard releaseAdmissionGate.eval frozenEmergencyReq == false
#guard releaseAdmissionGate.eval staleEpochReq == false

#guard match executeCertifiedPromote compliantReleaseReq with
  | .ok inv => inv.result == .promoted
  | .error _ => false

#guard match executeCertifiedPromote unsignedSbomReq with
  | .error _ => true
  | .ok _ => false

#guard (supplyRuntimeMonitor.enforceTrace initSupplyState
  [ .attestBuild true true,
    .buggySwapUnsignedDigest,
    .rotateKeys 3 3,
    .buggyReplayRevokedKey,
    .promoteSafe ]).finalState.unsignedSwapBreach == false

/-! ## 2. Proof-Carrying Agent Synthesis & Challenge Pipeline Checks -/

#guard match supplyChainSynthesisOutcome with
  | .certified cert => cert.roundsUsed == 2
  | .exhausted _ => false

#guard supplyChainAuditReport.overallPassed == true

#guard match supplyChainDynamicPipeline? with
  | .ok pipe => (pipe.run supplyChainAuditTarget).overallPassed == true
  | .error _ => false

#guard match supplyChainStrengtheningOutcome with
  | .strengthened cert => cert.roundsUsed == 2 && cert.addedThreats.length == 1
  | .exhausted _ => false

#guard (evalBehavioralContract supplyChainBehavioralBundle).isPassed == true

#guard (parsePortableAggressiveProfileE supplyChainAggressiveProfileJson "supply-chain").isOk == true

#guard match supplyChainQuantitativeSchedule? with
  | .ok rep => rep.overallPassed == true && rep.results.length >= 6
  | .error _ => false

/-- Kernel receipt enforcement: omitting `quintReceipt?` when
`requireLiveQuintReceipt = true` fails closed in `quintEscalationStage`. -/
theorem supplyChain_missing_receipt_rejected :
    (quintEscalationStage.run
      { maxDepth := 8, maxExpanded := 512,
        params := Lean.Json.mkObj [("requireLiveQuintReceipt", .bool true)] }
      { supplyChainAuditTarget with quintReceipt? := none }).isPassed = false :=
  quintEscalation_rejects_missing_live_receipt
    { maxDepth := 8, maxExpanded := 512,
      params := Lean.Json.mkObj [("requireLiveQuintReceipt", .bool true)] }
    { supplyChainAuditTarget with quintReceipt? := none }
    (by decide) rfl

/-- Kernel mutant-kill enforcement: a live Quint receipt with surviving mutants
(`1/2` killed) fails closed in `quintEscalationStage`. -/
theorem supplyChain_surviving_quint_mutant_rejected :
    let partialReceipt : QuintExecutionReceipt :=
      { moduleName := "supply_chain_artifact_provenance"
        backend := "zero-cli-ts"
        samplesExecuted := 1000
        stepsPerSample := 14
        status := "ok"
        findingCount := 0
        mutantsTotal := 2
        mutantsKilled := 1 }
    (quintEscalationStage.run
      { maxDepth := 8, maxExpanded := 512, params := Lean.Json.mkObj [] }
      { supplyChainAuditTarget with quintReceipt? := some partialReceipt }).isPassed = false :=
  quintEscalation_rejects_surviving_quint_mutants
    { maxDepth := 8, maxExpanded := 512, params := Lean.Json.mkObj [] }
    { supplyChainAuditTarget with
      quintReceipt? := some
        { moduleName := "supply_chain_artifact_provenance"
          backend := "zero-cli-ts"
          samplesExecuted := 1000
          stepsPerSample := 14
          status := "ok"
          findingCount := 0
          mutantsTotal := 2
          mutantsKilled := 1 } }
    supplyChainQntSpec
    { moduleName := "supply_chain_artifact_provenance"
      backend := "zero-cli-ts"
      samplesExecuted := 1000
      stepsPerSample := 14
      status := "ok"
      findingCount := 0
      mutantsTotal := 2
      mutantsKilled := 1 }
    rfl rfl (by decide) (by decide)

/-! ## 3. Monad-Transformer `DispatchM` Log-Preservation Check -/

#guard match supplyChainDispatchAudit with
  | (.error (.backendFatal .tlc _), st) =>
      st.outcomes.length == 1 && st.finalStatus == "ok"
  | _ => false

/-! ## 4. Kernel Soundness & Axiom Audit (`0 sorryAx`, `0 Lean.ofReduceBool`) -/

theorem supplyChain_monitor_preserves_zero_breach (trace : List SupplyAction) :
    supplyChainBusinessSpec.protocol.inv
      (supplyRuntimeMonitor.enforceTrace initSupplyState trace).finalState := by
  exact supplyRuntimeMonitor.enforceTrace_preserves_inv initSupplyState trace (by rfl)

#print axioms VerticalPooSpec.SupplyChain.ArtifactProvenanceMop.releasePolicyLattice_blocks_unsigned_swap
#print axioms VerticalPooSpec.SupplyChain.ArtifactProvenanceMop.releasePolicyLattice_blocks_frozen_promote
#print axioms VerticalPooSpec.SupplyChain.ArtifactProvenanceMop.safeReleaseSys_safe
#print axioms VerticalPooSpec.SupplyChain.ArtifactProvenanceMop.unsignedDigestSwap_separated_in_kernel
#print axioms VerticalPooSpec.SupplyChain.ArtifactProvenanceMop.revokedKeyReplay_separated_in_kernel
#print axioms VerticalPooSpec.SupplyChain.ArtifactProvenanceMop.safeRelease_translator_cannot_discriminate
#print axioms VerticalPooSpec.SupplyChain.ArtifactProvenanceMop.supplyChain_zeroCli_violation_skips_tlc
#print axioms Tests.SupplyChain.ArtifactProvenanceAudit.supplyChain_monitor_preserves_zero_breach
#print axioms Productions.SupplyChain.ArtifactProvenanceFixture.supplyChain_backward_oracle_sound
#print axioms Productions.SupplyChain.ArtifactProvenanceFixture.supplyChain_strengthening_sound
#print axioms Productions.SupplyChain.ArtifactProvenanceFixture.supplyChain_itf_replay_disproves_swap_mutant
#print axioms Tests.SupplyChain.ArtifactProvenanceAudit.supplyChain_missing_receipt_rejected
#print axioms Tests.SupplyChain.ArtifactProvenanceAudit.supplyChain_surviving_quint_mutant_rejected
#print axioms Productions.SupplyChain.ArtifactProvenanceFixture.supplyChainStatefulFailClosedLaw
#print axioms Productions.SupplyChain.ArtifactProvenanceFixture.supplyChain_rejects_ok_on_fault
#print axioms Productions.SupplyChain.ArtifactProvenanceFixture.supplyChain_rejects_partial_mutation

end Tests.SupplyChain.ArtifactProvenanceAudit

def main : IO Unit := do
  IO.println "SUPPLY-CHAIN-PROVENANCE-AUDIT-OK"
