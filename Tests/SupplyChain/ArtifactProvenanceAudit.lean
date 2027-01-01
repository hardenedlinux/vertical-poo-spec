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

end Tests.SupplyChain.ArtifactProvenanceAudit

def main : IO Unit := do
  IO.println "SUPPLY-CHAIN-PROVENANCE-AUDIT-OK"
