/-
  SPDX-FileCopyrightText: 2026 hardenedlinux and Contributors
  SPDX-License-Identifier: Apache-2.0

  Cloud KMS Custody & Multi-Tenant HSM Quorum Rotation Audit Tests
  (`Tests.Cloud.KmsCustodyAudit`).

  Verifies:
  1. `MOP.SimpleGeneric` (`SimplePolicy.all`) short-circuiting C4 policy gate
     and `:around` quarantine veto.
  2. Orthogonal `DeclarativeMetadata.Contract.conjoin` blame separation
     (`Failure.input` vs `Failure.logic`) over `MOP.Generic`.
  3. All 5 real Cloud KMS vulnerabilities caught by both hardened MOP gate and
     orthogonal joint contract.
  4. Top-level `LeanPoo.Challenge.fullAuditPipeline` & C4-guarded JSON overlay.
  5. Kernel proofs (`0 sorryAx`, `0 Lean.ofReduceBool`) and `#print axioms`.
-/

import Productions.Cloud.KmsCustodyFixture

namespace Tests.Cloud.KmsCustodyAudit

open VerticalPooSpec.Cloud.KmsCustodyMop
open Productions.Cloud.KmsCustodyFixture
open LeanPoo.Business
open LeanPoo.Challenge

/-! ## 1. Positive Path, Quarantine Veto & 5-Vulnerability Detection Checks -/

#guard kmsAccessPolicyGate.eval (activeNonExportableKey, validUnwrapReq) == true
#guard kmsAccessPolicyGate.eval (activeNonExportableKey, validJointRotationReq) == true
#guard kmsAccessPolicyGate.eval (quarantinedKey, validUnwrapReq) == false

#guard (runWithJointContract kmsLifecycleGeneric.eval (activeNonExportableKey, validUnwrapReq)).isOk == true
#guard (runWithJointContract kmsLifecycleGeneric.eval (activeNonExportableKey, validJointRotationReq)).isOk == true
#guard (runWithJointContract crossTenantUnwrapBug (activeNonExportableKey, crossTenantUnwrapReq)).isOk == false
#guard (runWithJointContract exportableDowngradeBug (activeNonExportableKey, exportNonExportableReq)).isOk == false

#guard allKmsVulnerabilitiesCaught == true
#guard kmsVulnerabilityReport.length == 5

/-! ## 2. Top-Level `LeanPoo.Challenge` & Dynamic JSON Overlay Checks -/

#guard (fullAuditPipeline.run hardenedKmsTarget).overallPassed == true
#guard (fullAuditPipeline.run translatorTrapKmsTarget).overallPassed == false
#guard (fullAuditPipeline.run buggyUnwrapKmsTarget).overallPassed == false
#guard (fullAuditPipeline.run unguardedHostKmsTarget).overallPassed == false

private def dynamicJsonAuditPassed : Bool :=
  match kmsDynamicPipeline? with
  | .ok pipe =>
      (pipe.run hardenedKmsTarget).overallPassed &&
      !(pipe.run translatorTrapKmsTarget).overallPassed &&
      pipe.budget.maxDepth == 12
  | .error _ => false

#guard dynamicJsonAuditPassed == true

/-! ## 2b. Quantitative Pool Isolation, Dual-Sided Gate, Phase Matrix & C4 JSON-POO Chain -/

#guard (evalPoolIsolationSamples "kms-pool" kmsPoolIsolationSamples).isPassed == true
#guard (evalDualSidedGate kmsDualSidedGateBundle).isPassed == true
#guard (evalPhaseBarrierMatrix kmsPhaseMatrixBundle).isPassed == true
#guard (evalBehavioralContract kmsBehavioralBundle).isPassed == true
#guard (parsePortableAggressiveProfileE kmsAggressiveProfileJson).isOk == true

#guard match kmsQuantitativeSchedule? with
  | .ok rep => rep.overallPassed && rep.results.length ≥ 8
  | .error _ => false

-- C4 `$sealed` and `$min` floors reject weakening attempts across the KMS prototype chain.
#guard (applyJsonPrototypeChain defaultPipeline
    (kmsQuantitativeOverlayLayers ++ [Lean.Json.mkObj [("requireMutantKill", .bool false)]])
    kmsQuantitativeRegistry).isOk == false
#guard (applyJsonPrototypeChain defaultPipeline
    (kmsQuantitativeOverlayLayers ++ [Lean.Json.mkObj [("maxDepth", .num 1)]])
    kmsQuantitativeRegistry).isOk == false

/-! ## 3. Kernel-Proved Handover, Monitor & Refutation Theorems -/

/-- Dual-quorum HSM custodian handover satisfies Track IX `JointQuorumLaw`
and prevents split-brain custodian takeover across epochs. -/
theorem kms_handover_prevents_split_brain
    (s : KmsKeyState) (req : KmsRequest)
    (hInv : kmsBusinessSpec.protocol.inv s)
    (hAuth : kmsBusinessSpec.protocol.authorized s req)
    (hRot : req.op = .rotateCustodians) :
    totalWeight oldCustodianWeight req.approvers ≥ oldCustodianThreshold ∧
      totalWeight newCustodianWeight req.approvers ≥ newCustodianThreshold :=
  ⟨kmsBusinessSpec_jointQuorum.meets_old_threshold s req hInv hAuth hRot,
   kmsBusinessSpec_jointQuorum.meets_new_threshold s req hInv hAuth hRot⟩

/-- Certified `kmsRuntimeMonitor` preserves `kmsSafeInv` across arbitrary traces. -/
theorem kms_monitor_preserves_isolation_and_handover
    (s₀ : KmsKeyState) (reqs : List KmsRequest) (hInit : kmsSafeInv s₀) :
    kmsSafeInv (kmsRuntimeMonitor.enforceTrace s₀ reqs).finalState :=
  kmsRuntimeMonitor.enforceTrace_preserves_inv s₀ reqs hInit

/-! ## 4. Kernel Axiom Hygiene Audit (`0 sorryAx`, `0 Lean.ofReduceBool`) -/

#print axioms VerticalPooSpec.Cloud.KmsCustodyMop.kmsJointContract_rejects_cross_tenant_input
#print axioms VerticalPooSpec.Cloud.KmsCustodyMop.kmsJointContract_rejects_nonExportable_export
#print axioms VerticalPooSpec.Cloud.KmsCustodyMop.kmsBusinessSpec_jointQuorum
#print axioms VerticalPooSpec.Cloud.KmsCustodyMop.kmsBusinessSpec_policyLattice
#print axioms VerticalPooSpec.Cloud.KmsCustodyMop.buggy_cross_tenant_unwrap_refuted_in_kernel
#print axioms VerticalPooSpec.Cloud.KmsCustodyMop.kmsCustodyQntSpec_frames_untouched_slots
#print axioms Productions.Cloud.KmsCustodyFixture.kmsTenantPoolIsolationLaw
#print axioms Productions.Cloud.KmsCustodyFixture.kmsEscalationGateLaw
#print axioms Productions.Cloud.KmsCustodyFixture.kmsStatefulFailClosedLaw
#print axioms Productions.Cloud.KmsCustodyFixture.kms_rejects_silent_fallback
#print axioms Productions.Cloud.KmsCustodyFixture.kms_rejects_partial_mutation
#print axioms Tests.Cloud.KmsCustodyAudit.kms_handover_prevents_split_brain
#print axioms Tests.Cloud.KmsCustodyAudit.kms_monitor_preserves_isolation_and_handover

#eval IO.println "KMS-CUSTODY-AUDIT-OK"

end Tests.Cloud.KmsCustodyAudit
