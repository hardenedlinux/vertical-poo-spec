import VerticalPooSpec.Vertical.Health.EmergencyAccess
import VerticalPooSpec.Vertical.Health.DisclosureChannel
import VerticalPooSpec.Functional.ObjectProfile
import LeanPoo.Object.Dataflow
import LeanPoo.Object.MOP
import LeanPoo.Functional.DeclarativeMetadata
import LeanPoo.Functional.ObjectContract
import LeanPoo.Business.Governance
import LeanPoo.Business.Projection
import LeanPoo.Business.Syntax
import LeanPoo.Quint.Spec
import LeanPoo.Quint.Emit
import LeanPoo.Quint.Orchestrator

/-!
Scheme-Style MOP/CLOS, Business-Interface, and Quint/TLC-Projected Healthcare
Clinical Disclosure & Emergency Break-Glass Governance (`EmergencyDisclosureMop`).

Unifies `VerticalPooSpec.Vertical.Health.{EmergencyAccess,DisclosureChannel}` with
all four latest `LeanPoo` pillars:

1. **Prototype Object Profiles & Object Contracts (`LeanPoo.Object.Dataflow` +
   `ObjectContract`)**: composable clinical disclosure channel profiles with
   reactive derived `ClinicalPolicy` and kernel theorem
   `healthProfile_requires_contract`.
2. **CLOS/Scheme-Style MOP Multiple Dispatch (`LeanPoo.Object.MOP`)**:
   `C4Dispatch` on `(ChannelSpec × ClinicalEvent)` with fluent
   `Multimethod.build`, non-bypassable `MOP.defaround` HIPAA/break-glass
   combinators, and `MOP.defprimary` channel specializations.
3. **Declarative `LeanPoo.Business` Rules & Dependent `DeclarativeMetadata.Contract`**:
   Horn-clause `forbid_rule` / `sealed_rule` / `threat_query`, certified
   `BusinessSpec`, and 5-atom relational `clinicalContract` catching buggy MOP
   dispatchers automatically via `Failure.logic`.
4. **Single-Source Quint / TLC Projection (`LeanPoo.Quint.{Spec,Emit,Orchestrator}`)**:
   bounded `QntSpec` with automatic frame-condition coverage theorem
   (`clinicalQntSpec_frames_untouched_slots`) and non-SMT TLC orchestration.
-/

namespace VerticalPooSpec.Vertical.Health.EmergencyDisclosureMop

open LeanPoo.Object
open LeanPoo.Object.Dataflow (Expr)
open LeanPoo.Object.Dataflow.Builder
open LeanPoo.Object.MethodCombination
open LeanPoo.Functional
open LeanPoo.Functional.DeclarativeMetadata
open LeanPoo.Proof
open LeanPoo.Business
open LeanPoo.Business.Syntax
open LeanPoo.Quint
open LeanPoo.Quint.Orchestrator
open VerticalPooSpec.Vertical.Health

/-! ## 1. Domain Policy, Clinical State, Events & C4 Dispatch Axes -/

/-- Clinical disclosure security policy derived reactively from a POO
`HealthProfileObject`. -/
structure ClinicalPolicy where
  requireTrustedDevice : Bool := true
  requireAuditAdvance : Bool := true
  requireDeidExternal : Bool := true
  maxBreakGlassDurationSec : Nat := 3600
  deriving DecidableEq, Repr

/-- Clinical disclosure channel specialization axis (`C4Dispatch`). -/
structure ChannelSpec where
  name : String
  external : Bool
  precedence : List String
  deriving DecidableEq, Repr

instance : C4Dispatch ChannelSpec where
  precedence c := c.precedence

/-- Authoritative stateful clinical break-glass & audit state. -/
structure ClinicalState where
  sessionActive : Bool
  sessionRevoked : Bool
  sessionPatient : String
  sessionExpirySec : Nat
  nowSec : Nat
  auditSeq : Nat
  disclosedCount : Nat
  deriving DecidableEq, Repr

/-- Clinical events routed via Scheme/CLOS MOP multiple dispatch. -/
inductive ClinicalEvent where
  | grantBreakGlass (patient : String) (incapacity treatment deviceTrusted : Bool) (durationSec : Nat)
  | revokeBreakGlass
  | advanceClock (deltaSec : Nat)
  | emergencyRead (recordPatient : String) (deviceTrusted auditLogged : Bool)
  | externalDisclose (recordPatient payloadClass purpose : String) (patientConsented auditLogged : Bool)
  deriving DecidableEq, Repr

def ClinicalEvent.precedence : ClinicalEvent → List String
  | .grantBreakGlass ..  => ["grant-break-glass", "clinical-event"]
  | .revokeBreakGlass    => ["revoke-break-glass", "clinical-event"]
  | .advanceClock ..     => ["advance-clock", "clinical-event"]
  | .emergencyRead ..    => ["emergency-read", "clinical-event"]
  | .externalDisclose .. => ["external-disclose", "clinical-event"]

instance : C4Dispatch ClinicalEvent where
  precedence := ClinicalEvent.precedence

/-! ## 2. Scheme-Style POO Profile (`Dataflow`) & `ObjectContract` -/

inductive ProfileKey where
  | channelName | precedence | requireTrustedDevice | requireAuditAdvance
  | requireDeidExternal | maxBreakGlassDurationSec | policy
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Hashable

abbrev ProfileValue : ProfileKey → Type
  | .channelName              => String
  | .precedence               => List String
  | .requireTrustedDevice     => Bool
  | .requireAuditAdvance      => Bool
  | .requireDeidExternal      => Bool
  | .maxBreakGlassDurationSec => Nat
  | .policy                   => ClinicalPolicy

abbrev HealthProfileObject := LeanPoo.Object.Dataflow.Instance ProfileKey ProfileValue

def defineHealthProfile
    (objName channelName : String) (precedence : List String)
    (requireTrustedDevice requireAuditAdvance requireDeidExternal : Bool)
    (maxBreakGlassDurationSec : Nat) :
    Except (LeanPoo.Object.Dataflow.Error ProfileKey) HealthProfileObject :=
  LeanPoo.Object.Dataflow.define objName do
    value .channelName channelName
    value .precedence precedence
    value .requireTrustedDevice requireTrustedDevice
    value .requireAuditAdvance requireAuditAdvance
    value .requireDeidExternal requireDeidExternal
    value .maxBreakGlassDurationSec maxBreakGlassDurationSec
    derived .policy
      ((fun dev aud deid dur =>
          { requireTrustedDevice := dev
            requireAuditAdvance := aud
            requireDeidExternal := deid
            maxBreakGlassDurationSec := dur })
        <$> Expr.need (Value := ProfileValue) .requireTrustedDevice
        <*> Expr.need (Value := ProfileValue) .requireAuditAdvance
        <*> Expr.need (Value := ProfileValue) .requireDeidExternal
        <*> Expr.need (Value := ProfileValue) .maxBreakGlassDurationSec)

def extendHealthProfileForChannel (parent : HealthProfileObject)
    (objName channelName : String) (precedence : List String)
    (maxBreakGlassDurationSec : Nat) :
    Except (LeanPoo.Object.Dataflow.Error ProfileKey) HealthProfileObject :=
  parent.extendWith objName do
    value .channelName channelName
    value .precedence precedence
    value .maxBreakGlassDurationSec maxBreakGlassDurationSec

def extendHealthProfileDisableDeid (parent : HealthProfileObject) (objName : String) :
    Except (LeanPoo.Object.Dataflow.Error ProfileKey) HealthProfileObject :=
  parent.extendWith objName do
    value .requireDeidExternal false

open LeanPoo.Functional.ObjectContract

private def profileShape : Contract HealthProfileObject ProfileKey Unit String :=
  VerticalPooSpec.Functional.ObjectProfile.shape
    [.channelName, .precedence, .requireTrustedDevice, .requireAuditAdvance,
     .requireDeidExternal, .maxBreakGlassDurationSec, .policy]

def healthProfileContract : Contract HealthProfileObject ProfileKey Unit String :=
  refine profileShape fun profile path =>
    match profile.read .channelName, profile.read .precedence,
          profile.read .requireTrustedDevice, profile.read .requireAuditAdvance,
          profile.read .requireDeidExternal, profile.read .maxBreakGlassDurationSec,
          profile.read .policy with
    | some cname, some prec, some dev, some aud, some deid, some dur, some pol =>
        (if cname.isEmpty then [.rejected (path ++ [.channelName]) "empty channel name"] else []) ++
        (if prec.isEmpty then [.rejected (path ++ [.precedence]) "empty C4 precedence"] else []) ++
        (if !dev then [.rejected (path ++ [.requireTrustedDevice]) "trusted device check cannot be disabled"] else []) ++
        (if !aud then [.rejected (path ++ [.requireAuditAdvance]) "audit log advancement cannot be disabled"] else []) ++
        (if !deid then [.rejected (path ++ [.requireDeidExternal]) "external de-identification cannot be disabled"] else []) ++
        (if dur == 0 || dur > 14400 then [.rejected (path ++ [.maxBreakGlassDurationSec]) "break-glass TTL must be in 1..14400s"] else []) ++
        (if pol != { requireTrustedDevice := dev, requireAuditAdvance := aud,
                     requireDeidExternal := deid, maxBreakGlassDurationSec := dur } then
          [.rejected (path ++ [.policy]) "derived ClinicalPolicy out of sync with profile slots"]
         else [])
    | _, _, _, _, _, _, _ => [.rejected path "missing clinical profile slot"]

def healthProfilePolicy? (profile : HealthProfileObject) : Option ClinicalPolicy :=
  VerticalPooSpec.Functional.ObjectProfile.read healthProfileContract profile .policy

theorem healthProfile_requires_contract (profile : HealthProfileObject) (pol : ClinicalPolicy)
    (hAcc : healthProfilePolicy? profile = some pol) :
    diagnose healthProfileContract profile [] = [] :=
  VerticalPooSpec.Functional.ObjectProfile.read_requires_contract healthProfileContract profile _ _ hAcc

/-! ## 3. Hardened Transition Semantics & Scheme/CLOS MOP Dispatch (`LeanPoo.Object.MOP`) -/

def clinicalStepOpt (policy : ClinicalPolicy) (channel : ChannelSpec)
    (s : ClinicalState) (ev : ClinicalEvent) : Option ClinicalState :=
  match ev with
  | .grantBreakGlass patient incapacity treatment deviceTrusted durationSec =>
      if !patient.isEmpty && incapacity && treatment &&
         (!policy.requireTrustedDevice || deviceTrusted) &&
         durationSec > 0 && durationSec ≤ policy.maxBreakGlassDurationSec then
        some
          { s with
            sessionActive := true
            sessionRevoked := false
            sessionPatient := patient
            sessionExpirySec := s.nowSec + durationSec
            auditSeq := s.auditSeq + 1 }
      else none
  | .revokeBreakGlass =>
      some
        { s with
          sessionActive := false
          sessionRevoked := true
          auditSeq := s.auditSeq + 1 }
  | .advanceClock deltaSec =>
      some { s with nowSec := s.nowSec + deltaSec }
  | .emergencyRead recordPatient deviceTrusted auditLogged =>
      if s.sessionActive && !s.sessionRevoked && s.nowSec ≤ s.sessionExpirySec &&
         (!policy.requireTrustedDevice || deviceTrusted) &&
         recordPatient == s.sessionPatient &&
         (!policy.requireAuditAdvance || auditLogged) then
        some
          { s with
            auditSeq := s.auditSeq + 1
            disclosedCount := s.disclosedCount + 1 }
      else none
  | .externalDisclose recordPatient payloadClass purpose patientConsented auditLogged =>
      if !recordPatient.isEmpty && !purpose.isEmpty &&
         (!(channel.external && policy.requireDeidExternal) ||
           payloadClass == "deidentified-summary" || patientConsented) &&
         (!policy.requireAuditAdvance || auditLogged) then
        some
          { s with
            auditSeq := s.auditSeq + 1
            disclosedCount := s.disclosedCount + 1 }
      else none

structure ClinicalDispatchCall where
  channel : ChannelSpec
  policy : ClinicalPolicy
  state : ClinicalState
  event : ClinicalEvent
  deriving DecidableEq, Repr

abbrev ClinicalMethod := Contribution ClinicalDispatchCall Option ClinicalState
abbrev ClinicalMultimethod :=
  Multimethod ClinicalDispatchCall ClinicalMethod (Option ClinicalState)

def emptyClinicalDispatcher : ClinicalMultimethod :=
  Multimethod.standard 2
    (fun call => [C4Dispatch.precedence call.channel, C4Dispatch.precedence call.event])
    (fun _ => none)

/-- Hardened CLOS/Scheme MOP dispatcher built via `Multimethod.build`,
`MOP.defaround`, `MOP.defprimary`, and `MOP.on2`. -/
def hardenedClinicalDispatcher? : Except MultimethodError ClinicalMultimethod :=
  emptyClinicalDispatcher.build do
    MOP.defaround [.any, .prototype "emergency-read"] fun next call =>
      match call.event with
      | .emergencyRead recordPatient deviceTrusted auditLogged =>
          if call.state.sessionActive && !call.state.sessionRevoked &&
             call.state.nowSec ≤ call.state.sessionExpirySec &&
             (!call.policy.requireTrustedDevice || deviceTrusted) &&
             recordPatient == call.state.sessionPatient &&
             (!call.policy.requireAuditAdvance || auditLogged) then
            next ()
          else none
      | _ => none
    MOP.defaround [.prototype "external-research", .prototype "external-disclose"] fun next call =>
      match call.event with
      | .externalDisclose _ payloadClass _ consented auditLogged =>
          if (!call.policy.requireDeidExternal || payloadClass == "deidentified-summary" || consented) &&
             (!call.policy.requireAuditAdvance || auditLogged) then
            next ()
          else none
      | _ => none
    MOP.defprimary (MOP.on2 "clinical-channel" "clinical-event") fun _ call =>
      clinicalStepOpt call.policy call.channel call.state call.event

/-! ## 4. Declarative `LeanPoo.Business` Rules & Dependent `DeclarativeMetadata.Contract` -/

def revokedOrExpiredReadForbidRule : SealedGuard ClinicalState ClinicalEvent :=
  forbid_rule "forbid-revoked-or-expired-read" (s : ClinicalState) (e : ClinicalEvent)
    reason: "revoked, inactive, or expired break-glass session strictly forbids emergency PHI read"
    :- match e with
       | .emergencyRead _ _ _ =>
           (!s.sessionActive || s.sessionRevoked || s.nowSec > s.sessionExpirySec) = true
       | _ => False

def patientBoundEmergencyReadRule : SealedGuard ClinicalState ClinicalEvent :=
  sealed_rule "sealed-patient-bound-emergency-read" (s : ClinicalState) (e : ClinicalEvent)
    reason: "emergency read must match sessionPatient, use a trusted device, and log audit"
    :- match e with
       | .emergencyRead recP dev aud =>
           recP = s.sessionPatient ∧ dev = true ∧ aud = true
       | _ => True

def revokedSessionDisclosureThreat : ThreatGoal ClinicalState :=
  threat_query "revoked-session-disclosure" (s : ClinicalState)
    severity: "critical"
    ?- (s.sessionRevoked && decide (s.disclosedCount > 0))

def clinicalBaseSpec (policy : ClinicalPolicy) (channel : ChannelSpec) :
    BusinessSpec ClinicalState ClinicalEvent where
  name := "health/emergency-disclosure-base"
  protocol :=
    { inv := fun s => !(s.sessionActive && s.sessionRevoked) = true
      authorized := fun s e => (clinicalStepOpt policy channel s e).isSome
      transition := fun s e s' => clinicalStepOpt policy channel s e = some s'
      step_sound := fun s e s' hInv _ hTrans => by
        cases e with
        | grantBreakGlass pat inc trt dev dur =>
            dsimp only [clinicalStepOpt] at hTrans
            split at hTrans
            · injection hTrans with hEq; subst hEq; rfl
            · cases hTrans
        | revokeBreakGlass =>
            simp only [clinicalStepOpt, Option.some.injEq] at hTrans
            subst hTrans; rfl
        | advanceClock delta =>
            simp only [clinicalStepOpt, Option.some.injEq] at hTrans
            subst hTrans; exact hInv
        | emergencyRead recP dev aud =>
            dsimp only [clinicalStepOpt] at hTrans
            split at hTrans
            · injection hTrans with hEq; subst hEq; exact hInv
            · cases hTrans
        | externalDisclose recP pay pur cons aud =>
            dsimp only [clinicalStepOpt] at hTrans
            split at hTrans
            · injection hTrans with hEq; subst hEq; exact hInv
            · cases hTrans }
  threats := [revokedSessionDisclosureThreat]

def clinicalHardenedSpec (policy : ClinicalPolicy) (channel : ChannelSpec) :
    BusinessSpec ClinicalState ClinicalEvent :=
  withSealedGuard revokedOrExpiredReadForbidRule
    (clinicalBaseSpec policy channel) (clinicalBaseSpec policy channel)

/-- Five relational contract atoms checked across every clinical MOP invocation. -/
inductive HealthAtom where
  | justifiedTrustedGrant
  | patientBoundRead
  | activeUnrevokedSession
  | deidentifiedExternal
  | monotoneAuditLog
  deriving DecidableEq, Repr

def clinicalRule : Formula HealthAtom :=
  .both (.atom .justifiedTrustedGrant)
    (.both (.atom .patientBoundRead)
      (.both (.atom .activeUnrevokedSession)
        (.both (.atom .deidentifiedExternal)
          (.atom .monotoneAuditLog))))

def healthAtomMeaning (atom : HealthAtom) (call : ClinicalDispatchCall)
    (result : Option ClinicalState) : Prop :=
  match result with
  | none => True
  | some next =>
      let s := call.state
      match atom with
      | .justifiedTrustedGrant =>
          match call.event with
          | .grantBreakGlass _ inc trt dev _ =>
              inc = true ∧ trt = true ∧ (call.policy.requireTrustedDevice = false ∨ dev = true)
          | .emergencyRead _ dev _ =>
              call.policy.requireTrustedDevice = false ∨ dev = true
          | _ => True
      | .patientBoundRead =>
          match call.event with
          | .emergencyRead recP _ _ => recP = s.sessionPatient
          | _ => True
      | .activeUnrevokedSession =>
          match call.event with
          | .emergencyRead _ _ _ =>
              s.sessionActive = true ∧ s.sessionRevoked = false ∧ s.nowSec ≤ s.sessionExpirySec
          | _ => True
      | .deidentifiedExternal =>
          match call.event with
          | .externalDisclose _ payload _ consented _ =>
              (call.channel.external = true ∧ call.policy.requireDeidExternal = true) →
                (payload = "deidentified-summary" ∨ consented = true)
          | _ => True
      | .monotoneAuditLog =>
          match call.event with
          | .emergencyRead _ _ auditLogged =>
              (call.policy.requireAuditAdvance = false ∨ auditLogged = true) ∧ next.auditSeq > s.auditSeq
          | .externalDisclose _ _ _ _ auditLogged =>
              (call.policy.requireAuditAdvance = false ∨ auditLogged = true) ∧ next.auditSeq > s.auditSeq
          | _ => next.auditSeq ≥ s.auditSeq

instance healthAtomDecidable (atom : HealthAtom) (call : ClinicalDispatchCall)
    (result : Option ClinicalState) : Decidable (healthAtomMeaning atom call result) := by
  cases result with
  | none => exact isTrue trivial
  | some next =>
      cases atom <;> unfold healthAtomMeaning
      · cases call.event <;> infer_instance
      · cases call.event <;> infer_instance
      · cases call.event <;> infer_instance
      · cases call.event <;> infer_instance
      · cases call.event <;> infer_instance

def clinicalContract :
    DeclarativeMetadata.Contract HealthAtom ClinicalDispatchCall (Option ClinicalState) where
  input :=
    { name := "clinical-session-consistent"
      holds := fun call => !(call.state.sessionActive && call.state.sessionRevoked) = true
      decide := fun _ => inferInstance }
  output :=
    { name := "optional-clinical-state"
      holds := fun _ => True
      decide := fun _ => inferInstance }
  meaning := healthAtomMeaning
  decide := healthAtomDecidable
  rule := clinicalRule

def invokeClinicalChecked (dispatcher : ClinicalMultimethod) (call : ClinicalDispatchCall) :
    Except (Failure MultimethodError)
      (Invocation clinicalContract dispatcher.call call) :=
  clinicalContract.invoke dispatcher.call call

theorem invokeClinicalChecked_guarantees
    (dispatcher : ClinicalMultimethod) (call : ClinicalDispatchCall)
    (receipt : Invocation clinicalContract dispatcher.call call) :
    healthAtomMeaning .justifiedTrustedGrant call receipt.result ∧
    healthAtomMeaning .patientBoundRead call receipt.result ∧
    healthAtomMeaning .activeUnrevokedSession call receipt.result ∧
    healthAtomMeaning .deidentifiedExternal call receipt.result ∧
    healthAtomMeaning .monotoneAuditLog call receipt.result := by
  have h := receipt.logic
  simp only [clinicalContract, clinicalRule, Formula.Holds] at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-! ## 5. Single-Source Quint / TLC Projection -/

def clinicalQntSpec : QntSpec :=
  QntSpec.stack
    [ projectThreatInvariants
        [ ("active_and_revoked",
            QntExpr.and (.var "sessionActive") (.var "sessionRevoked"))
        , ("disclosed_after_revoke",
            .var "disclosedAfterRevoke") ]
    , QntSpec.addActions
        [ { name := "grantBreakGlass"
            guards := [ QntExpr.not (.var "sessionActive") ]
            updates :=
              [ ("sessionActive", .bool true)
              , ("sessionRevoked", .bool false)
              , ("auditSeq", QntExpr.add (.var "auditSeq") (.int 1)) ] }
        , { name := "revokeBreakGlass"
            guards := [ .var "sessionActive" ]
            updates :=
              [ ("sessionActive", .bool false)
              , ("sessionRevoked", .bool true)
              , ("auditSeq", QntExpr.add (.var "auditSeq") (.int 1)) ] }
        , { name := "emergencyRead"
            guards :=
              [ .var "sessionActive"
              , QntExpr.not (.var "sessionRevoked") ]
            updates :=
              [ ("auditSeq", QntExpr.add (.var "auditSeq") (.int 1)) ] } ]
    , QntSpec.addVars
        [ { name := "sessionActive", ty := .bool, init := .bool false }
        , { name := "sessionRevoked", ty := .bool, init := .bool false }
        , { name := "auditSeq", ty := .int, init := .int 0 }
        , { name := "disclosedAfterRevoke", ty := .bool, init := .bool false } ] ]
    (QntSpec.empty "cedar_health_emergency_disclosure")

theorem clinicalQntSpec_frames_untouched_slots :
    ∀ act ∈ clinicalQntSpec.actions, ∀ v ∈ clinicalQntSpec.vars,
      v.name ∈ act.updatedVars ∨ v.name ∈ clinicalQntSpec.frameVars act := by
  intro act _ v hv
  exact frameVars_cover_all_vars clinicalQntSpec act v hv

def clinicalTlcOrchestratorConfig : OrchestratorConfig :=
  { enableZeroCli := true
    preferRustFuzz := false
    enableTlcEscalation := true
    enableApalacheEscalation := false
    stopOnFirstViolation := true
    maxSamples := 2000
    maxSteps := 16
    seed := 42 }

def clinicalQntSource : String :=
  clinicalQntSpec.emitModule

/-! ## 6. Constructive Kernel Safety Theorems (`0 sorryAx`, `0 native_decide`, `0 Classical.choice`) -/

theorem clinicalStepOpt_blocks_revoked_read
    (policy : ClinicalPolicy) (channel : ChannelSpec) (s : ClinicalState)
    (recP : String) (dev aud : Bool)
    (hRev : s.sessionRevoked = true) :
    clinicalStepOpt policy channel s (.emergencyRead recP dev aud) = none := by
  simp [clinicalStepOpt, hRev]

theorem clinicalStepOpt_blocks_cross_patient_read
    (policy : ClinicalPolicy) (channel : ChannelSpec) (s : ClinicalState)
    (recP : String) (dev aud : Bool)
    (hNe : recP ≠ s.sessionPatient) :
    clinicalStepOpt policy channel s (.emergencyRead recP dev aud) = none := by
  have hBeq : (recP == s.sessionPatient) = false := beq_false_of_ne hNe
  simp [clinicalStepOpt, hBeq]

theorem clinicalStepOpt_advances_audit_on_emergency_read
    (policy : ClinicalPolicy) (channel : ChannelSpec) (s s' : ClinicalState)
    (recP : String) (dev aud : Bool)
    (hStep : clinicalStepOpt policy channel s (.emergencyRead recP dev aud) = some s') :
    s'.auditSeq = s.auditSeq + 1 := by
  dsimp only [clinicalStepOpt] at hStep
  split at hStep
  · injection hStep with hEq; subst hEq; rfl
  · cases hStep

end VerticalPooSpec.Vertical.Health.EmergencyDisclosureMop
