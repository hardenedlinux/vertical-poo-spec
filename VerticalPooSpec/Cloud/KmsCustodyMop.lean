/-
  SPDX-FileCopyrightText: 2026 hardenedlinux and Contributors
  SPDX-License-Identifier: Apache-2.0

  Cloud KMS Custody & Multi-Tenant HSM Quorum Rotation Formal Model
  (`VerticalPooSpec.Cloud.KmsCustodyMop`).

  Real production cloud-infrastructure vertical specification showcasing all
  latest `LeanPoo` pillars:
  1. Monad-free short-form CLOS multiple dispatch (`LeanPoo.Object.MOP.SimpleGeneric`
     with `SimplePolicy.all` short-circuiting C4 policy admission gate).
  2. Monad-free standard CLOS multiple dispatch (`LeanPoo.Object.MOP.Generic`
     with `:around` / `:primary` / `:refine` key-lifecycle execution).
  3. Strictly orthogonal contracts composed via `DeclarativeMetadata.Contract.conjoin`
     (`tenantIsolationContract.conjoin hsmQuorumContract`), keeping MOP unaware
     of contract blame (`Failure.input` vs `Failure.output` vs `Failure.logic`).
  4. Constructive Track IX governance & policy laws (`JointQuorumLaw` for live
     HSM custodian epoch handover, `PolicyLatticeLaw` over Belnap four-valued
     policy composition, `RuntimeMonitor`, and kernel `refuteBusinessThreats`).
  5. Single-source Quint/TLC projection (`QntSpec` + frame-completeness proof)
     and Scheme host `CallsiteGuardSpec`.

  Every theorem is proved strictly inside the Lean 4 kernel (`0 sorryAx`,
  `0 native_decide`).
-/

import LeanPoo.Object.MOP
import LeanPoo.Functional.DeclarativeMetadata
import LeanPoo.Business.Reconfiguration
import LeanPoo.Business.Monitor
import LeanPoo.Business.Projection
import LeanPoo.Quint.Spec
import LeanPoo.Verification.RefinementPremisesModel

namespace VerticalPooSpec.Cloud.KmsCustodyMop

open LeanPoo.Object
open LeanPoo.Object.MethodCombination
open LeanPoo.Functional.DeclarativeMetadata
open LeanPoo.Business
open LeanPoo.Proof
open LeanPoo.Quint
open LeanPoo.Verification

/-! ## 1. Multi-Tenant Cloud KMS & HSM Custodian Domain Types -/

/-- Lifecycle state of a Cloud KMS customer-managed key (CMK). -/
inductive KeyStatus where
  | active
  | rotating
  | retired
  | destroyed
  deriving DecidableEq, Repr

/-- Custodian epoch identifier for live HSM quorum rotation. -/
inductive CustodianEpoch where
  | epochA
  | epochB
  deriving DecidableEq, Repr

/-- Cryptographic custody operation requested against a CMK. -/
inductive KmsOpKind where
  | unwrapDek
  | rotateCustodians
  | exportMaterial
  | retireKey
  deriving DecidableEq, Repr

/-- Authoritative state of one Cloud KMS customer-managed key entry. -/
structure KmsKeyState where
  ownerTenant : String
  status : KeyStatus
  currentEpoch : CustodianEpoch
  exportable : Bool
  quarantined : Bool
  crossTenantLeak : Bool
  splitBrainHandover : Bool
  deriving DecidableEq, Repr

/-- Incoming KMS API request carrying caller identity, target epoch, HSM
custodian approvals, and independent multi-authority policy decisions. -/
structure KmsRequest where
  callerTenant : String
  op : KmsOpKind
  targetEpoch : CustodianEpoch
  approvers : List String
  policyVotes : List PolicyDecision
  deriving DecidableEq, Repr

/-- Result of executing a KMS custody operation. -/
structure KmsOutcome where
  nextState : KmsKeyState
  releasedToTenant : Option String
  exportedRawMaterial : Bool
  admitted : Bool
  deriving DecidableEq, Repr

/-! ## 2. Live HSM Custodian Weights & Dual-Quorum Handover (`JointQuorumLaw`) -/

def oldCustodianWeight : String → Nat
  | "hsm-a1" => 2
  | "hsm-a2" => 2
  | "hsm-a3" => 2
  | _        => 0

def newCustodianWeight : String → Nat
  | "hsm-b1" => 2
  | "hsm-b2" => 2
  | "hsm-b3" => 2
  | _        => 0

def oldCustodianThreshold : Nat := 4
def newCustodianThreshold : Nat := 4

def eligibleCustodian (p : String) : Bool :=
  oldCustodianWeight p > 0 || newCustodianWeight p > 0

def hasJointCustodianQuorum (s : KmsKeyState) (req : KmsRequest) : Bool :=
  decide req.approvers.Nodup &&
  req.approvers.all eligibleCustodian &&
  decide (totalWeight oldCustodianWeight req.approvers ≥ oldCustodianThreshold) &&
  decide (totalWeight newCustodianWeight req.approvers ≥ newCustodianThreshold) &&
  !s.quarantined

/-- Track IX four-valued Belnap policy lattice aggregation combining independent
KMS org-policy, SCP, and key-policy votes via fail-closed `denyOverrides`. -/
def aggregateKmsVotes (votes : List PolicyDecision) : PolicyDecision :=
  votes.foldl denyOverrides .abstain

def kmsPolicyPermits (req : KmsRequest) : Bool :=
  match aggregateKmsVotes req.policyVotes with
  | .permit => true
  | _ => false

/-! ## 3. Monad-Free `MOP.SimpleGeneric` (`SimplePolicy.all`) Policy Gate -/

private def stateDispatchTag (s : KmsKeyState) : List String :=
  if s.quarantined then ["QuarantinedVault", "HsmProtected", "KmsState"]
  else ["HsmProtected", "KmsState"]

private def opDispatchTag (op : KmsOpKind) : List String :=
  match op with
  | .unwrapDek        => ["UnwrapDek", "KmsOp"]
  | .rotateCustodians => ["RotateCustodians", "KmsOp"]
  | .exportMaterial   => ["ExportMaterial", "KmsOp"]
  | .retireKey        => ["RetireKey", "KmsOp"]

instance : C4Dispatch KmsKeyState where
  precedence s := stateDispatchTag s

instance : C4Dispatch KmsRequest where
  precedence req := opDispatchTag req.op

/-- Short-circuiting C4 multi-argument admission gate using monad-free
`MOP.SimpleGeneric` over `SimplePolicy.all`:
- Every applicable C4 item method MUST return `true`.
- `QuarantinedVault` `:around` unconditionally short-circuits to `false`.
- Zero monads (`Id` / `StateT` / `Except`), zero embedded contracts! -/
def kmsAccessPolicyGate : MOP.SimpleGeneric (KmsKeyState × KmsRequest) Bool Bool :=
  (MOP.SimpleGeneric.binary (policy := SimplePolicy.all)).extend
    [ MOP.item2 "KmsState" "KmsOp" fun (s, req) =>
        s.status == .active && req.callerTenant == s.ownerTenant && kmsPolicyPermits req,
      MOP.item2 "HsmProtected" "UnwrapDek" fun (s, req) =>
        req.targetEpoch == s.currentEpoch,
      MOP.item2 "HsmProtected" "RotateCustodians" fun (s, req) =>
        req.targetEpoch != s.currentEpoch && hasJointCustodianQuorum s req,
      MOP.item2 "HsmProtected" "ExportMaterial" fun (s, req) =>
        s.exportable && hasJointCustodianQuorum s req,
      MOP.aroundSimple2 "QuarantinedVault" "KmsOp" fun _ _ => false ]

/-! ## 4. Monad-Free `MOP.Generic` Key-Lifecycle Dispatcher -/

private def rejectOutcome (s : KmsKeyState) : KmsOutcome :=
  { nextState := s
    releasedToTenant := none
    exportedRawMaterial := false
    admitted := false }

/-- Total, arity-safe, monad-free CLOS multiple-dispatch executor for Cloud KMS
key lifecycle operations. Completely unaware of contracts (strict orthogonality). -/
def kmsLifecycleGeneric : MOP.Generic (KmsKeyState × KmsRequest) KmsOutcome :=
  (MOP.Generic.binary (onMissing := fun (s, _) => rejectOutcome s)).extend
    [ MOP.primary2 "KmsState" "KmsOp" fun _ (s, _) => rejectOutcome s,
      MOP.primary2 "HsmProtected" "UnwrapDek" fun _ (s, req) =>
        if kmsAccessPolicyGate.eval (s, req) then
          { nextState := s
            releasedToTenant := some req.callerTenant
            exportedRawMaterial := false
            admitted := true }
        else
          rejectOutcome s,
      MOP.primary2 "HsmProtected" "RotateCustodians" fun _ (s, req) =>
        if kmsAccessPolicyGate.eval (s, req) then
          { nextState := { s with currentEpoch := req.targetEpoch }
            releasedToTenant := none
            exportedRawMaterial := false
            admitted := true }
        else
          rejectOutcome s,
      MOP.primary2 "HsmProtected" "ExportMaterial" fun _ (s, req) =>
        if kmsAccessPolicyGate.eval (s, req) then
          { nextState := s
            releasedToTenant := some req.callerTenant
            exportedRawMaterial := true
            admitted := true }
        else
          rejectOutcome s,
      MOP.primary2 "HsmProtected" "RetireKey" fun _ (s, req) =>
        if kmsAccessPolicyGate.eval (s, req) then
          { nextState := { s with status := .retired }
            releasedToTenant := none
            exportedRawMaterial := false
            admitted := true }
        else
          rejectOutcome s,
      MOP.around2 "QuarantinedVault" "KmsOp" fun _ (s, _) => rejectOutcome s ]

/-! ## 5. Strictly Orthogonal Contracts Composed via `Contract.conjoin` -/

inductive TenantAtom where
  | releaseMatchesOwner
  deriving DecidableEq, Repr

inductive CustodyAtom where
  | nonExportableNeverExports
  | admittedRequiresPolicyPermit
  deriving DecidableEq, Repr

/-- Independent Contract 1: Multi-tenant isolation & active-key precondition. -/
def tenantIsolationContract : Contract TenantAtom (KmsKeyState × KmsRequest) KmsOutcome where
  input :=
    { name := "kms-caller-matches-owner"
      holds := fun (s, req) => s.ownerTenant = req.callerTenant ∧ s.status = .active
      decide := fun _ => inferInstance }
  output :=
    { name := "kms-no-leak-flag"
      holds := fun out => out.nextState.crossTenantLeak = false
      decide := fun _ => inferInstance }
  meaning := fun _ (s, _) out =>
    out.releasedToTenant = none ∨ out.releasedToTenant = some s.ownerTenant
  decide := fun _ _ _ => inferInstance
  rule := .atom .releaseMatchesOwner

/-- Independent Contract 2: HSM non-exportability & four-valued policy permit. -/
def hsmQuorumContract : Contract CustodyAtom (KmsKeyState × KmsRequest) KmsOutcome where
  input :=
    { name := "kms-not-quarantined"
      holds := fun (s, _) => s.quarantined = false
      decide := fun _ => inferInstance }
  output :=
    { name := "kms-no-split-brain-flag"
      holds := fun out => out.nextState.splitBrainHandover = false
      decide := fun _ => inferInstance }
  meaning := fun atom (s, req) out =>
    match atom with
    | .nonExportableNeverExports =>
        out.exportedRawMaterial = true → s.exportable = true
    | .admittedRequiresPolicyPermit =>
        out.admitted = true → kmsPolicyPermits req = true
  decide := fun atom _ _ =>
    match atom with
    | .nonExportableNeverExports => inferInstance
    | .admittedRequiresPolicyPermit => inferInstance
  rule := .both (.atom .nonExportableNeverExports) (.atom .admittedRequiresPolicyPermit)

/-- Joint orthogonal contract composed via `Contract.conjoin` — wraps
`kmsLifecycleGeneric.asExecutor` (or any alternative dispatcher) from the
outside without coupling contracts into `MOP.Generic`! -/
def kmsJointContract :
    Contract (Sum TenantAtom CustodyAtom) (KmsKeyState × KmsRequest) KmsOutcome :=
  tenantIsolationContract.conjoin hsmQuorumContract

/-- Execute any `(KmsKeyState × KmsRequest) → KmsOutcome` dispatcher under the
joint orthogonal contract (`kmsJointContract`). -/
def runWithJointContract (exec : (KmsKeyState × KmsRequest) → KmsOutcome)
    (pair : KmsKeyState × KmsRequest) :
    Except (Failure Empty)
      (Invocation kmsJointContract (fun p => (Except.ok (exec p, ()) : Except Empty (KmsOutcome × Unit))) pair) :=
  kmsJointContract.invoke (fun p => (Except.ok (exec p, ()) : Except Empty (KmsOutcome × Unit))) pair

/-- Kernel theorem: cross-tenant caller is rejected at `Failure.input` BEFORE
the underlying dispatcher is even invoked (`Contract.conjoin_rejects_left_input`). -/
theorem kmsJointContract_rejects_cross_tenant_input
    (exec : (KmsKeyState × KmsRequest) → KmsOutcome)
    (s : KmsKeyState) (req : KmsRequest)
    (hDiff : s.ownerTenant ≠ req.callerTenant) :
    runWithJointContract exec (s, req) =
      .error (.input kmsJointContract.input.name) :=
  Contract.conjoin_rejects_left_input tenantIsolationContract hsmQuorumContract
    (fun p => Except.ok (exec p, ())) (s, req) (fun h => hDiff h.1)

/-- Kernel theorem: any buggy dispatcher that exports raw material from a
non-exportable HSM key is caught by the right constituent's `.logic` blame! -/
theorem kmsJointContract_rejects_nonExportable_export
    (exec : (KmsKeyState × KmsRequest) → KmsOutcome)
    (s : KmsKeyState) (req : KmsRequest) (out : KmsOutcome)
    (hOwner : s.ownerTenant = req.callerTenant)
    (hAct : s.status = .active)
    (hNotQ : s.quarantined = false)
    (hNonExp : s.exportable = false)
    (hExec : exec (s, req) = out)
    (hNoLeak : out.nextState.crossTenantLeak = false)
    (hNoSplit : out.nextState.splitBrainHandover = false)
    (hExported : out.exportedRawMaterial = true) :
    runWithJointContract exec (s, req) = .error .logic := by
  refine Contract.conjoin_rejects_right_logic tenantIsolationContract hsmQuorumContract
    (fun p => Except.ok (exec p, ())) (s, req) out ()
    ⟨hOwner, hAct⟩ hNotQ (by simp [hExec]) hNoLeak hNoSplit ?_
  intro hBoth
  have hImp := hBoth.1 hExported
  rw [hNonExp] at hImp
  cases hImp

/-! ## 6. `BusinessSpec`, `RuntimeMonitor` & Kernel Backward Refutation -/

def kmsSafeInv (s : KmsKeyState) : Prop :=
  s.crossTenantLeak = false ∧ s.splitBrainHandover = false

instance (s : KmsKeyState) : Decidable (kmsSafeInv s) := by
  unfold kmsSafeInv
  infer_instance

def kmsSafeStep (s : KmsKeyState) (req : KmsRequest) : KmsKeyState :=
  if !s.quarantined && kmsAccessPolicyGate.eval (s, req) then
    match req.op with
    | .rotateCustodians => { s with currentEpoch := req.targetEpoch }
    | .retireKey => { s with status := .retired }
    | _ => s
  else s

def kmsRawSpec : BusinessSpec KmsKeyState KmsRequest where
  name := "cloud-kms-custody-spec"
  protocol :=
    { inv := kmsSafeInv
      authorized := fun s req => kmsAccessPolicyGate.eval (s, req) = true
      transition := fun s req s' => s' = kmsSafeStep s req
      step_sound := by
        intro s req s' hInv _ hStep
        subst hStep
        unfold kmsSafeStep
        split
        · cases req.op <;> exact hInv
        · exact hInv }
  threats :=
    [ { name := "cross-tenant-dek-leak", isAttack := fun s => s.crossTenantLeak },
      { name := "split-brain-hsm-handover", isAttack := fun s => s.splitBrainHandover } ]

def kmsJointQuorumGuard : SealedGuard KmsKeyState KmsRequest :=
  jointQuorumGuard "kms-hsm-joint-quorum"
    oldCustodianWeight newCustodianWeight oldCustodianThreshold newCustodianThreshold
    (fun _ req => req.op = .rotateCustodians)
    (fun _ req => req.approvers)
    (fun _ p => eligibleCustodian p = true)

def kmsPolicyLatticeGuard : SealedGuard KmsKeyState KmsRequest :=
  policyLatticeGuard "kms-policy-lattice"
    (fun _ req => aggregateKmsVotes req.policyVotes)

/-- Hardened `BusinessSpec` layering both Track IX sealed guards (`JointQuorumLaw`
and `PolicyLatticeLaw`) onto `kmsRawSpec`. -/
def kmsBusinessSpec : BusinessSpec KmsKeyState KmsRequest :=
  let withQ := withSealedGuard kmsJointQuorumGuard kmsRawSpec kmsRawSpec
  withSealedGuard kmsPolicyLatticeGuard withQ withQ

/-- Kernel-proved Track IX `JointQuorumLaw` for `kmsBusinessSpec`. -/
theorem kmsBusinessSpec_jointQuorum :
    JointQuorumLaw kmsBusinessSpec
      oldCustodianWeight newCustodianWeight oldCustodianThreshold newCustodianThreshold
      (fun _ req => req.op = .rotateCustodians)
      (fun _ req => req.approvers)
      (fun _ p => eligibleCustodian p = true) where
  distinct_approvers := fun _ _ _ hAuth hRot => (hAuth.1.2 hRot).1
  eligible_approvers := fun _ _ _ hAuth hRot => (hAuth.1.2 hRot).2.1
  meets_old_threshold := fun _ _ _ hAuth hRot => (hAuth.1.2 hRot).2.2.1
  meets_new_threshold := fun _ _ _ hAuth hRot => (hAuth.1.2 hRot).2.2.2

/-- Kernel-proved Track IX `PolicyLatticeLaw` for `kmsBusinessSpec`. -/
theorem kmsBusinessSpec_policyLattice :
    PolicyLatticeLaw kmsBusinessSpec
      (fun (_ : KmsKeyState) (req : KmsRequest) => aggregateKmsVotes req.policyVotes) :=
  withSealedGuard_policyLattice _ "kms-policy-lattice"
    (fun (_ : KmsKeyState) (req : KmsRequest) => aggregateKmsVotes req.policyVotes)

/-- Certified executable `RuntimeMonitor` suppressing unauthorized KMS requests. -/
def kmsRuntimeMonitor : RuntimeMonitor kmsBusinessSpec where
  decideAuth := fun s req =>
    kmsAccessPolicyGate.eval (s, req) &&
    (req.op != .rotateCustodians || hasJointCustodianQuorum s req) &&
    kmsPolicyPermits req
  applyStep := fun s req => some (kmsSafeStep s req)
  sound_auth := by
    intro s req hTrue
    simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne] at hTrue
    rcases hTrue with ⟨⟨hGate, hRotOrQ⟩, hPerm⟩
    refine ⟨⟨hGate, ?_⟩, ?_⟩
    · intro hRot
      cases hRotOrQ with
      | inl hNeq => exact False.elim (hNeq hRot)
      | inr hQ =>
          unfold hasJointCustodianQuorum at hQ
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hQ
          exact ⟨hQ.1.1.1.1, hQ.1.1.1.2, hQ.1.1.2, hQ.1.2⟩
    · unfold kmsPolicyPermits at hPerm
      cases hAgg : aggregateKmsVotes req.policyVotes with
      | permit => simp [kmsPolicyLatticeGuard, policyLatticeGuard, failClosedAdmits, hAgg]
      | abstain => rw [hAgg] at hPerm; cases hPerm
      | deny => rw [hAgg] at hPerm; cases hPerm
      | conflict => rw [hAgg] at hPerm; cases hPerm
  sound_step := fun _ _ _ _ h => by
    injection h with hEq
    exact hEq.symm

/-- Minimal finite model for kernel backward-search refutation of a buggy
cross-tenant DEK unwrap implementation. -/
structure MiniKmsState where
  ownerIsAlpha : Bool
  active : Bool
  leakedCrossTenant : Bool
  deriving DecidableEq, Repr

inductive MiniKmsAction where
  | unwrapSameTenant
  | buggyUnwrapCrossTenant
  deriving DecidableEq, Repr

def allMiniKmsStates : List MiniKmsState :=
  [false, true].flatMap fun o =>
    [false, true].flatMap fun a =>
      [false, true].map fun l => ⟨o, a, l⟩

def miniKmsBuggyNext (s : MiniKmsState) : List (MiniKmsAction × MiniKmsState) :=
  if s.active then
    [ (.unwrapSameTenant, s),
      (.buggyUnwrapCrossTenant, { s with leakedCrossTenant := true }) ]
  else []

def miniKmsSafeNext (s : MiniKmsState) : List (MiniKmsAction × MiniKmsState) :=
  if s.active then [(.unwrapSameTenant, s)] else []

def miniKmsBuggySys : BackwardSystem MiniKmsState MiniKmsAction :=
  BackwardSystem.ofForwardStep
    (fun s => s.ownerIsAlpha && s.active && !s.leakedCrossTenant)
    allMiniKmsStates miniKmsBuggyNext

def miniKmsSafeSys : BackwardSystem MiniKmsState MiniKmsAction :=
  BackwardSystem.ofForwardStep
    (fun s => s.ownerIsAlpha && s.active && !s.leakedCrossTenant)
    allMiniKmsStates miniKmsSafeNext

def miniKmsSpec : BusinessSpec MiniKmsState MiniKmsAction where
  name := "mini-kms-isolation"
  protocol :=
    { inv := fun s => !s.leakedCrossTenant
      authorized := fun _ _ => True
      transition := fun s a s' => (a, s') ∈ miniKmsSafeNext s
      step_sound := by
        intro s a s' hInv _ hStep
        unfold miniKmsSafeNext at hStep
        split at hStep
        · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hStep
          rcases hStep with ⟨_, rfl⟩
          exact hInv
        · cases hStep }
  threats :=
    [ { name := "cross-tenant-dek-leak", isAttack := fun s => s.leakedCrossTenant } ]

def buggyCrossTenantAttack? : BackwardRefuteResult MiniKmsState MiniKmsAction :=
  refuteBusinessThreats miniKmsSpec miniKmsBuggySys allMiniKmsStates 4 64

/-- **Kernel Backward-Search Disproof**: proves inside Lean's kernel (`0 sorryAx`)
that omitting the `callerTenant == ownerTenant` check makes cross-tenant DEK
leakage reachable from an initial active KMS key state. -/
theorem buggy_cross_tenant_unwrap_refuted_in_kernel :
    ¬ (∀ s, Reachable miniKmsBuggySys.isInit miniKmsBuggySys.stepRel s →
      miniKmsSpec.anyThreatActive s = false) := by
  have hRes : ∃ tr, buggyCrossTenantAttack? = .refuted tr := by
    refine ⟨⟨⟨true, true, false⟩, [(.buggyUnwrapCrossTenant, ⟨true, true, true⟩)]⟩, rfl⟩
  rcases hRes with ⟨tr, hEq⟩
  exact refuteBusinessThreats_disproves_safety miniKmsSpec miniKmsBuggySys
    allMiniKmsStates 4 64 tr hEq

/-! ## 7. Single-Source Quint/TLC Projection & Scheme Callsite Guard -/

def kmsCustodyQntSpec : QntSpec :=
  QntSpec.stack
    [ QntSpec.addInvariants
        [ { name := "no_cross_tenant_leak"
            expr := QntExpr.not (.var "crossTenantLeak") },
          { name := "no_split_brain_handover"
            expr := QntExpr.not (.var "splitBrainHandover") } ],
      QntSpec.addActions
        [ { name := "unwrap_dek"
            guards :=
              [ QntExpr.eq (.var "statusActive") (.bool true),
                QntExpr.eq (.var "quarantined") (.bool false) ]
            updates := [] },
          { name := "rotate_custodians"
            guards :=
              [ QntExpr.eq (.var "statusActive") (.bool true),
                QntExpr.eq (.var "quarantined") (.bool false) ]
            updates :=
              [ ("epochB", QntExpr.not (.var "epochB")) ] } ],
      QntSpec.addVars
        [ { name := "statusActive", ty := .bool, init := .bool true },
          { name := "quarantined", ty := .bool, init := .bool false },
          { name := "epochB", ty := .bool, init := .bool false },
          { name := "crossTenantLeak", ty := .bool, init := .bool false },
          { name := "splitBrainHandover", ty := .bool, init := .bool false } ] ]
    (QntSpec.empty "cloud_kms_custody")

theorem kmsCustodyQntSpec_frames_untouched_slots :
    ∀ act ∈ kmsCustodyQntSpec.actions, ∀ v ∈ kmsCustodyQntSpec.vars,
      v.name ∈ act.updatedVars ∨ v.name ∈ kmsCustodyQntSpec.frameVars act := by
  intro act _ v hv
  exact frameVars_cover_all_vars kmsCustodyQntSpec act v hv

/-- Scheme host callsite guard verifying borrow-then-check mediation before
unwrapping a DEK or rotating HSM custodians. -/
def schemeKmsUnwrapGuard : CallsiteGuardSpec :=
  { calleeTokens := ["(kms-key-entry-ref"]
    guardTokens := ["kms-tenant-and-quorum-ok?"]
    windowLines := 3 }

end VerticalPooSpec.Cloud.KmsCustodyMop
