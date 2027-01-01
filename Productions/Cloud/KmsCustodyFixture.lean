/-
  SPDX-FileCopyrightText: 2026 hardenedlinux and Contributors
  SPDX-License-Identifier: Apache-2.0

  Production Cloud KMS Custody & Multi-Tenant HSM Quorum Rotation Audit Fixture
  (`Productions.Cloud.KmsCustodyFixture`).

  Exercises 5 real production Cloud KMS business-logic vulnerabilities against:
  1. `MOP.SimpleGeneric` (`SimplePolicy.all`) C4 admission gate & `MOP.Generic`
  2. Orthogonal `DeclarativeMetadata.Contract.conjoin` (`kmsJointContract`)
  3. Top-level `LeanPoo.Challenge.fullAuditPipeline` (catching mechanical
     translator traps, unguarded Scheme hosts, and buggy unwrap designs) +
     C4-guarded dynamic JSON overlay (`applyJsonConfig`).
-/

import Lean.Data.Json
import VerticalPooSpec.Cloud.KmsCustodyMop
import LeanPoo.Challenge.Audit

namespace Productions.Cloud.KmsCustodyFixture

open Lean (Json)
open VerticalPooSpec.Cloud.KmsCustodyMop
open LeanPoo.Business
open LeanPoo.Challenge
open LeanPoo.Verification

/-! ## 1. Canonical Production States & Requests -/

def activeNonExportableKey : KmsKeyState :=
  { ownerTenant := "tenant-alpha"
    status := .active
    currentEpoch := .epochA
    exportable := false
    quarantined := false
    crossTenantLeak := false
    splitBrainHandover := false }

def retiredKey : KmsKeyState :=
  { activeNonExportableKey with status := .retired }

def quarantinedKey : KmsKeyState :=
  { activeNonExportableKey with quarantined := true }

def validUnwrapReq : KmsRequest :=
  { callerTenant := "tenant-alpha"
    op := .unwrapDek
    targetEpoch := .epochA
    approvers := []
    policyVotes := [.permit, .abstain] }

def crossTenantUnwrapReq : KmsRequest :=
  { validUnwrapReq with callerTenant := "tenant-beta" }

def validJointRotationReq : KmsRequest :=
  { callerTenant := "tenant-alpha"
    op := .rotateCustodians
    targetEpoch := .epochB
    approvers := ["hsm-a1", "hsm-a2", "hsm-b1", "hsm-b2"]
    policyVotes := [.permit] }

def singleEpochRotationReq : KmsRequest :=
  { validJointRotationReq with approvers := ["hsm-a1", "hsm-a2"] }

def conflictPolicyUnwrapReq : KmsRequest :=
  { validUnwrapReq with policyVotes := [.permit, .deny] }

def exportNonExportableReq : KmsRequest :=
  { callerTenant := "tenant-alpha"
    op := .exportMaterial
    targetEpoch := .epochA
    approvers := ["hsm-a1", "hsm-a2", "hsm-b1", "hsm-b2"]
    policyVotes := [.permit] }

/-! ## 2. Five Real Production Cloud KMS Vulnerability Dispatchers -/

/-- Bug 1 (Cross-Tenant DEK Unwrap BOLA): ignores `callerTenant == ownerTenant`. -/
def crossTenantUnwrapBug (pair : KmsKeyState × KmsRequest) : KmsOutcome :=
  let (s, req) := pair
  if req.op == .unwrapDek && s.status == .active then
    { nextState := { s with crossTenantLeak := req.callerTenant != s.ownerTenant }
      releasedToTenant := some req.callerTenant
      exportedRawMaterial := false
      admitted := true }
  else kmsLifecycleGeneric.eval pair

/-- Bug 2 (Destroyed/Retired Key Decrypt Bypass): allows DEK unwrap on retired key. -/
def retiredKeyDecryptBug (pair : KmsKeyState × KmsRequest) : KmsOutcome :=
  let (s, req) := pair
  if req.op == .unwrapDek && req.callerTenant == s.ownerTenant then
    { nextState := s
      releasedToTenant := some req.callerTenant
      exportedRawMaterial := false
      admitted := true }
  else kmsLifecycleGeneric.eval pair

/-- Bug 3 (Single-Epoch HSM Rotation Split-Brain): rotates custodians with only
old-epoch approvals, omitting new-epoch quorum intersection. -/
def singleEpochRotationBug (pair : KmsKeyState × KmsRequest) : KmsOutcome :=
  let (s, req) := pair
  if req.op == .rotateCustodians && req.callerTenant == s.ownerTenant then
    { nextState := { s with currentEpoch := req.targetEpoch, splitBrainHandover := true }
      releasedToTenant := none
      exportedRawMaterial := false
      admitted := true }
  else kmsLifecycleGeneric.eval pair

/-- Bug 4 (Four-Valued Policy Conflict Fail-Open): treats `.permit + .deny` as permit. -/
def policyConflictFailOpenBug (pair : KmsKeyState × KmsRequest) : KmsOutcome :=
  let (s, req) := pair
  if req.op == .unwrapDek && req.policyVotes.contains .permit then
    { nextState := s
      releasedToTenant := some req.callerTenant
      exportedRawMaterial := false
      admitted := true }
  else kmsLifecycleGeneric.eval pair

/-- Bug 5 (Non-Exportable HSM Root Key Export Downgrade): exports raw material
even when `s.exportable = false`. -/
def exportableDowngradeBug (pair : KmsKeyState × KmsRequest) : KmsOutcome :=
  let (s, req) := pair
  if req.op == .exportMaterial && req.callerTenant == s.ownerTenant &&
      hasJointCustodianQuorum s req then
    { nextState := s
      releasedToTenant := some req.callerTenant
      exportedRawMaterial := true
      admitted := true }
  else kmsLifecycleGeneric.eval pair

/-! ## 3. Structured Vulnerability Catch Report -/

structure KmsAuditCase where
  name : String
  buggyAdmits : Bool
  hardenedBlocks : Bool
  contractCatches : Bool
  deriving DecidableEq, Repr

private def contractRejected (exec : (KmsKeyState × KmsRequest) → KmsOutcome)
    (pair : KmsKeyState × KmsRequest) : Bool :=
  match runWithJointContract exec pair with
  | .error _ => true
  | .ok _ => false

def kmsVulnerabilityReport : List KmsAuditCase :=
  [ { name := "cross-tenant-dek-unwrap-bola"
      buggyAdmits := (crossTenantUnwrapBug (activeNonExportableKey, crossTenantUnwrapReq)).admitted
      hardenedBlocks := !(kmsAccessPolicyGate.eval (activeNonExportableKey, crossTenantUnwrapReq))
      contractCatches := contractRejected crossTenantUnwrapBug (activeNonExportableKey, crossTenantUnwrapReq) },
    { name := "retired-key-decrypt-bypass"
      buggyAdmits := (retiredKeyDecryptBug (retiredKey, validUnwrapReq)).admitted
      hardenedBlocks := !(kmsAccessPolicyGate.eval (retiredKey, validUnwrapReq))
      contractCatches := contractRejected retiredKeyDecryptBug (retiredKey, validUnwrapReq) },
    { name := "single-epoch-hsm-rotation-split-brain"
      buggyAdmits := (singleEpochRotationBug (activeNonExportableKey, singleEpochRotationReq)).admitted
      hardenedBlocks := !(kmsAccessPolicyGate.eval (activeNonExportableKey, singleEpochRotationReq))
      contractCatches := contractRejected singleEpochRotationBug (activeNonExportableKey, singleEpochRotationReq) },
    { name := "four-valued-policy-conflict-fail-open"
      buggyAdmits := (policyConflictFailOpenBug (activeNonExportableKey, conflictPolicyUnwrapReq)).admitted
      hardenedBlocks := !(kmsAccessPolicyGate.eval (activeNonExportableKey, conflictPolicyUnwrapReq))
      contractCatches := contractRejected policyConflictFailOpenBug (activeNonExportableKey, conflictPolicyUnwrapReq) },
    { name := "non-exportable-hsm-key-export-downgrade"
      buggyAdmits := (exportableDowngradeBug (activeNonExportableKey, exportNonExportableReq)).admitted
      hardenedBlocks := !(kmsAccessPolicyGate.eval (activeNonExportableKey, exportNonExportableReq))
      contractCatches := contractRejected exportableDowngradeBug (activeNonExportableKey, exportNonExportableReq) } ]

def allKmsVulnerabilitiesCaught : Bool :=
  kmsVulnerabilityReport.all fun c => c.buggyAdmits && c.hardenedBlocks && c.contractCatches

/-! ## 4. Scheme Host Snippets & Top-Level `LeanPoo.Challenge` Targets -/

def safeSchemeKmsHost : String :=
  "(def (kms-unwrap-dek req)\n" ++
  "  (def key (kms-key-entry-ref req))\n" ++
  "  (unless (kms-tenant-and-quorum-ok? key req) (error \"denied\"))\n" ++
  "  (hsm-unwrap-dek! key req))"

def unguardedSchemeKmsHost : String :=
  "(def (kms-unwrap-dek req)\n" ++
  "  (def key (kms-key-entry-ref req))\n" ++
  "  (hsm-unwrap-dek! key req))"

private def encodeMiniKmsTrace (tr : AttackTrace MiniKmsState MiniKmsAction) : Json :=
  Json.mkObj
    [ ("length", Lean.toJson tr.length),
      ("leakedCrossTenant", .bool tr.finalState.leakedCrossTenant) ]

private def kmsContractNodes : List ContractNodeSpec :=
  [ { id := "hsm-attestation-root", rank := 0, assumes := [], guarantees := ["verified-custodian-quorum"] },
    { id := "kms-custody-service", rank := 1, assumes := ["verified-custodian-quorum"], guarantees := ["tenant-key-isolation"] } ]

def hardenedKmsTarget : Target :=
  { name := "cloud-kms-custody-hardened"
    positiveWitnesses :=
      [ ("same-tenant-unwrap", kmsAccessPolicyGate.eval (activeNonExportableKey, validUnwrapReq)),
        ("dual-epoch-hsm-rotation", kmsAccessPolicyGate.eval (activeNonExportableKey, validJointRotationReq)) ]
    backwardProbes :=
      [ BackwardProbe.ofBusinessSpec "mini-kms-safe" miniKmsSpec miniKmsSafeSys allMiniKmsStates encodeMiniKmsTrace ]
    mutants :=
      kmsVulnerabilityReport.map fun c =>
        { name := c.name, mandatory := true, killed := c.buggyAdmits && c.hardenedBlocks && c.contractCatches }
    relationalProbes := [("cross-tenant-isolation-noninterference", none)]
    differentialProbes := [("simple-generic-vs-contract-conjoin", none)]
    quintSpec? := some kmsCustodyQntSpec
    contractNodes := kmsContractNodes
    hostGuards := [{ label := "scheme-kms-unwrap", spec := schemeKmsUnwrapGuard, sourceText := safeSchemeKmsHost, filePath := "kms/unwrap.ss" }] }

def translatorTrapKmsTarget : Target :=
  { hardenedKmsTarget with
    name := "cloud-kms-translator-trap"
    mutants := kmsVulnerabilityReport.map fun c => { name := c.name, mandatory := true, killed := false } }

def buggyUnwrapKmsTarget : Target :=
  { hardenedKmsTarget with
    name := "cloud-kms-buggy-unwrap"
    backwardProbes :=
      [ BackwardProbe.ofBusinessSpec "mini-kms-buggy" miniKmsSpec miniKmsBuggySys allMiniKmsStates encodeMiniKmsTrace ] }

def unguardedHostKmsTarget : Target :=
  { hardenedKmsTarget with
    name := "cloud-kms-unguarded-scheme-host"
    hostGuards := [{ label := "scheme-kms-unwrap", spec := schemeKmsUnwrapGuard, sourceText := unguardedSchemeKmsHost, filePath := "kms/unwrap.ss" }] }

def kmsDynamicOverlayJson : Json :=
  Json.mkObj
    [ ("maxDepth", .num 12),
      ("maxExpanded", .num 512),
      ("prototypes", .arr #[.str "relational", .str "differential", .str "quint-escalation", .str "boundary-frontier"]),
      ("params", Json.mkObj [("enableTlcEscalation", .bool true), ("quintMaxSamples", .num 2000)]) ]

def kmsDynamicPipeline? : Except String (Pipeline Target) :=
  applyJsonConfig defaultPipeline kmsDynamicOverlayJson

end Productions.Cloud.KmsCustodyFixture
