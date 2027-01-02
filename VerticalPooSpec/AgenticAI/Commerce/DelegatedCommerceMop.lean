import VerticalPooSpec.AgenticAI.Commerce.SharedBudget
import VerticalPooSpec.Functional.ObjectProfile
import LeanPoo.Object.Dataflow
import LeanPoo.Object.MOP
import LeanPoo.Functional.DeclarativeMetadata
import LeanPoo.Functional.ObjectContract
import LeanPoo.Business.Modular
import LeanPoo.Business.Projection
import LeanPoo.Business.Syntax
import LeanPoo.Quint.Spec
import LeanPoo.Quint.Emit
import LeanPoo.Quint.Orchestrator

/-!
Scheme-Style MOP/CLOS, Business-Interface, and Quint/TLC-Projected Agentic AI
Commerce Multi-Hop Delegation Governance (`DelegatedCommerceMop`).

Unifies `VerticalPooSpec.AgenticAI.Commerce.SharedBudget` with all four latest
`LeanPoo` pillars:

1. **Prototype Object Profiles & Object Contracts (`LeanPoo.Object.Dataflow` +
   `ObjectContract`)**: composable commerce delegation tier profiles with
   reactive derived `CommercePolicy` and kernel theorem
   `commerceProfile_requires_contract`.
2. **CLOS/Scheme-Style MOP Multiple Dispatch (`LeanPoo.Object.MOP`)**:
   `C4Dispatch` on `(AgentTier × CommerceEvent)` with fluent `Multimethod.build`,
   non-bypassable `MOP.defaround` security combinators, and `MOP.defprimary`
   tier specializations (`grandchild-agent` → `delegated-agent` → `commerce-agent`).
3. **Declarative `LeanPoo.Business` Rules & Dependent `DeclarativeMetadata.Contract`**:
   Horn-clause `forbid_rule` / `sealed_rule` / `threat_query`, certified
   `RuntimeMonitor`, and 5-atom relational `commerceContract` catching buggy
   MOP dispatchers automatically via `Failure.logic`.
4. **Single-Source Quint / TLC Projection (`LeanPoo.Quint.{Spec,Emit,Orchestrator}`)**:
   bounded `QntSpec` with automatic frame-condition coverage theorem
   (`commerceQntSpec_frames_untouched_slots`) and non-SMT TLC orchestration.
-/

namespace VerticalPooSpec.AgenticAI.Commerce.DelegatedCommerceMop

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
open VerticalPooSpec.AgenticAI.Commerce

/-! ## 1. Domain Policy, Events & C4 Dispatch Axes -/

/-- Delegation security policy derived reactively from a POO `CommerceProfileObject`. -/
structure CommercePolicy where
  maxDelegationDepth : Nat
  enforceSharedAncestorCaps : Bool := true
  requireCheckoutBinding : Bool := true
  deriving DecidableEq, Repr

/-- Unified commerce control events over authoritative `SharedBudget`. -/
inductive CommerceEvent where
  | reserve (expectedRevision : Nat) (steps : List Delegation)
      (offer : MerchantOffer) (purchase : Purchase)
  | revoke (mandateId : String)
  | advanceClock (newNow : Nat)
  deriving DecidableEq, Repr

def CommerceEvent.opPrecedence : CommerceEvent → List String
  | .reserve _ _ _ _ => ["reserve-purchase", "spend-op", "commerce-op"]
  | .revoke _ => ["revoke-mandate", "control-op", "commerce-op"]
  | .advanceClock _ => ["advance-clock", "control-op", "commerce-op"]

/-- Agent tier C4 precedence descriptor for Axis 1 of Scheme/CLOS MOP dispatch. -/
structure AgentTier where
  precedence : List String
  deriving DecidableEq, Repr

instance : C4Dispatch AgentTier where
  precedence t := t.precedence

instance : C4Dispatch CommerceEvent where
  precedence e := e.opPrecedence

/-! ## 2. Scheme-Style Prototype Profiles & Object Contracts -/

inductive CommerceProfileKey where
  | tierName
  | tierPrecedence
  | maxDelegationDepth
  | enforceSharedAncestorCaps
  | requireCheckoutBinding
  | commercePolicy
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Hashable

abbrev CommerceProfileValue : CommerceProfileKey → Type
  | .tierName => String
  | .tierPrecedence => List String
  | .maxDelegationDepth => Nat
  | .enforceSharedAncestorCaps => Bool
  | .requireCheckoutBinding => Bool
  | .commercePolicy => CommercePolicy

abbrev CommerceProfileObject :=
  LeanPoo.Object.Dataflow.Instance CommerceProfileKey CommerceProfileValue

def defineCommerceProfile (name tierName : String) (tierPrecedence : List String)
    (maxDepth : Nat) (enforceCaps : Bool := true) (requireBinding : Bool := true) :
    Except (LeanPoo.Object.Dataflow.Error CommerceProfileKey) CommerceProfileObject :=
  LeanPoo.Object.Dataflow.define name do
    LeanPoo.Object.Dataflow.Builder.value .tierName tierName
    value .tierPrecedence tierPrecedence
    value .maxDelegationDepth maxDepth
    value .enforceSharedAncestorCaps enforceCaps
    value .requireCheckoutBinding requireBinding
    derived .commercePolicy
      ((fun d c b =>
          ({ maxDelegationDepth := d
             enforceSharedAncestorCaps := c
             requireCheckoutBinding := b } : CommercePolicy))
        <$> Expr.need (Value := CommerceProfileValue) .maxDelegationDepth
        <*> Expr.need (Value := CommerceProfileValue) .enforceSharedAncestorCaps
        <*> Expr.need (Value := CommerceProfileValue) .requireCheckoutBinding)

def extendCommerceProfileForTier (parent : CommerceProfileObject)
    (name tierName : String) (tierPrecedence : List String) (maxDepth : Nat) :
    Except (LeanPoo.Object.Dataflow.Error CommerceProfileKey) CommerceProfileObject :=
  parent.extendWith name do
    value .tierName tierName
    value .tierPrecedence tierPrecedence
    value .maxDelegationDepth maxDepth

def extendCommerceProfileDisableCaps (parent : CommerceProfileObject) (name : String) :
    Except (LeanPoo.Object.Dataflow.Error CommerceProfileKey) CommerceProfileObject :=
  parent.extendWith name do
    value .enforceSharedAncestorCaps false

private def commerceProfileShape :
    ObjectContract.Contract CommerceProfileObject CommerceProfileKey Unit String :=
  VerticalPooSpec.Functional.ObjectProfile.shape
    [ .tierName, .tierPrecedence, .maxDelegationDepth
    , .enforceSharedAncestorCaps, .requireCheckoutBinding, .commercePolicy ]

/-- Object Contract rejecting unsafe agentic-commerce profiles (zero depth,
disabled shared ancestor caps, or disabled merchant checkout binding). -/
def commerceProfileContract :
    ObjectContract.Contract CommerceProfileObject CommerceProfileKey Unit String :=
  ObjectContract.refine commerceProfileShape fun profile path =>
    match profile.read .tierName, profile.read .tierPrecedence,
          profile.read .maxDelegationDepth, profile.read .enforceSharedAncestorCaps,
          profile.read .requireCheckoutBinding, profile.read .commercePolicy with
    | some tn, some tp, some md, some ec, some rb, some pol =>
        (if tn.isEmpty then [.rejected (path ++ [.tierName]) "empty tier name"] else []) ++
        (if tp.isEmpty then [.rejected (path ++ [.tierPrecedence]) "empty tier precedence"] else []) ++
        (if md == 0 then [.rejected (path ++ [.maxDelegationDepth]) "maxDelegationDepth must be >= 1"] else []) ++
        (if !ec then [.rejected (path ++ [.enforceSharedAncestorCaps]) "shared ancestor caps must be enabled"] else []) ++
        (if !rb then [.rejected (path ++ [.requireCheckoutBinding]) "checkout commitment binding must be enabled"] else []) ++
        (if pol != { maxDelegationDepth := md, enforceSharedAncestorCaps := ec, requireCheckoutBinding := rb } then
           [.rejected (path ++ [.commercePolicy]) "derived commercePolicy mismatch"] else [])
    | _, _, _, _, _, _ => [.rejected path "incomplete commerce profile slots"]

def commerceProfileIssues (profile : CommerceProfileObject) :
    List (ObjectContract.Issue CommerceProfileKey String) :=
  ObjectContract.diagnose commerceProfileContract profile []

def commerceProfilePolicy? (profile : CommerceProfileObject) : Option CommercePolicy :=
  VerticalPooSpec.Functional.ObjectProfile.read commerceProfileContract profile .commercePolicy

theorem commerceProfile_requires_contract (profile : CommerceProfileObject) (pol : CommercePolicy)
    (accepted : commerceProfilePolicy? profile = some pol) :
    ObjectContract.diagnose commerceProfileContract profile [] = [] :=
  VerticalPooSpec.Functional.ObjectProfile.read_requires_contract commerceProfileContract profile _ _ accepted

/-! ## 3. Hardened Pure Transitions -/

def hardenedReserve (policy : CommercePolicy) (state : SharedBudget)
    (expectedRevision : Nat) (steps : List Delegation)
    (offer : MerchantOffer) (purchase : Purchase) : Option SharedBudget :=
  if steps.length ≤ policy.maxDelegationDepth &&
      policy.enforceSharedAncestorCaps &&
      policy.requireCheckoutBinding then
    state.reserve expectedRevision steps offer purchase
  else none

def advanceClock (state : SharedBudget) (newNow : Nat) : Option SharedBudget :=
  if state.now ≤ newNow then
    some { state with now := newNow, revision := state.revision + 1 }
  else none

def commerceStepOpt (policy : CommercePolicy) (state : SharedBudget) :
    CommerceEvent → Option SharedBudget
  | .reserve rev steps offer purchase =>
      hardenedReserve policy state rev steps offer purchase
  | .revoke mandateId => some (state.revoke mandateId)
  | .advanceClock newNow => advanceClock state newNow

def stepCommerce (policy : CommercePolicy) (state : SharedBudget)
    (ev : CommerceEvent) : SharedBudget :=
  (commerceStepOpt policy state ev).getD state

def runCommerce (policy : CommercePolicy) (state : SharedBudget) :
    List CommerceEvent → SharedBudget
  | [] => state
  | ev :: rest => runCommerce policy (stepCommerce policy state ev) rest

/-! ## 4. Idiomatic Scheme/CLOS MOP Multiple Dispatch (`LeanPoo.Object.MOP`) -/

structure CommerceDispatchCall where
  tier : AgentTier
  policy : CommercePolicy
  state : SharedBudget
  event : CommerceEvent
  deriving DecidableEq, Repr

abbrev CommerceMethod := Contribution CommerceDispatchCall Option SharedBudget
abbrev CommerceMultimethod :=
  Multimethod CommerceDispatchCall CommerceMethod (Option SharedBudget)

def emptyCommerceDispatcher : CommerceMultimethod :=
  Multimethod.standard 2
    (fun call => [C4Dispatch.precedence call.tier, C4Dispatch.precedence call.event])
    (fun _ => none)

/-- Hardened CLOS/Scheme MOP dispatcher built via `Multimethod.build`,
`MOP.defaround`, `MOP.defprimary`, and `MOP.on2`.

Non-bypassable `:around` combinators enforce delegation depth, atomic revision
matching, ancestor revocation, checkout-commitment binding, and shared root/parent
caps across every agent tier specialization. -/
def hardenedCommerceDispatcher? : Except MultimethodError CommerceMultimethod :=
  emptyCommerceDispatcher.build do
    MOP.defaround [.any, .prototype "reserve-purchase"] fun next call =>
      match call.event with
      | .reserve expectedRev steps offer purchase =>
          let lineageIds := call.state.root.mandateId :: steps.map (·.child.mandateId)
          let noRevoked := lineageIds.all (fun id => !call.state.revokedMandateIds.contains id)
          if expectedRev == call.state.revision &&
              steps.length ≤ call.policy.maxDelegationDepth &&
              noRevoked &&
              purchase.terms == offer.terms &&
              call.state.spentMinor + purchase.terms.amountMinor ≤ call.state.root.totalCap then
            next ()
          else none
      | _ => none
    MOP.defprimary (MOP.on2 "commerce-agent" "reserve-purchase") fun _ call =>
      match call.event with
      | .reserve rev steps offer purchase =>
          hardenedReserve call.policy call.state rev steps offer purchase
      | _ => none
    MOP.defprimary (MOP.on2 "delegated-agent" "reserve-purchase") fun next call =>
      match call.event with
      | .reserve _ steps _ _ => if steps.length ≥ 1 then next () else none
      | _ => none
    MOP.defprimary (MOP.on2 "grandchild-agent" "reserve-purchase") fun next call =>
      match call.event with
      | .reserve _ steps _ _ => if steps.length ≥ 2 then next () else none
      | _ => none
    MOP.defprimary (MOP.on2 "commerce-agent" "revoke-mandate") fun _ call =>
      match call.event with
      | .revoke id => some (call.state.revoke id)
      | _ => none
    MOP.defprimary (MOP.on2 "commerce-agent" "advance-clock") fun _ call =>
      match call.event with
      | .advanceClock t => advanceClock call.state t
      | _ => none

/-! ## 5. Declarative `LeanPoo.Business` Spec & Dependent Execution Contract -/

def revokedLineageForbidRule : SealedGuard SharedBudget CommerceEvent :=
  forbid_rule "revoked-ancestor-forbids-spend" (s : SharedBudget) (e : CommerceEvent)
    reason: "revoked root or ancestor mandate strictly forbids descendant spend"
    :- match e with
       | .reserve _ steps _ _ =>
           let ids := s.root.mandateId :: steps.map (·.child.mandateId)
           ids.any (fun id => s.revokedMandateIds.contains id) = true
       | _ => False

def commerceRootCapThreat : ThreatGoal SharedBudget :=
  threat_query "root-cap-exceeded" (s : SharedBudget)
    severity: "critical"
    ?- decide (s.spentMinor > s.root.totalCap)

def commerceBaseSpec (policy : CommercePolicy) :
    BusinessSpec SharedBudget CommerceEvent where
  name := "agentic-ai/delegated-commerce-base"
  protocol :=
    { inv := fun s => s.spentMinor ≤ s.root.totalCap
      authorized := fun s e => (commerceStepOpt policy s e).isSome
      transition := fun s e s' => commerceStepOpt policy s e = some s'
      step_sound := fun s e s' hInv _ hTrans => by
        cases e with
        | reserve rev steps offer purchase =>
            dsimp only [commerceStepOpt, hardenedReserve] at hTrans
            split at hTrans
            · unfold SharedBudget.reserve at hTrans
              split at hTrans <;> simp_all
              split at hTrans <;> simp_all
              rcases hTrans with ⟨hcap, _, rfl⟩
              simpa [SharedBudget.spentMinor, Nat.add_comm] using hcap
            · cases hTrans
        | revoke id =>
            simp only [commerceStepOpt, Option.some.injEq] at hTrans
            subst hTrans
            exact hInv
        | advanceClock t =>
            dsimp only [commerceStepOpt, advanceClock] at hTrans
            split at hTrans
            · injection hTrans with hEq
              subst hEq
              exact hInv
            · cases hTrans }
  threats := [commerceRootCapThreat]

def commerceHardenedSpec (policy : CommercePolicy) :
    BusinessSpec SharedBudget CommerceEvent :=
  withSealedGuard revokedLineageForbidRule (commerceBaseSpec policy) (commerceBaseSpec policy)

/-- Five relational contract atoms checked across every MOP commerce invocation. -/
inductive CommerceAtom where
  | rootCapConserved
  | ancestorCapsConserved
  | revokedLineageBlocked
  | checkoutTermsBound
  | revisionAndClockValid
  deriving DecidableEq, Repr

def commerceRule : Formula CommerceAtom :=
  .both (.atom .rootCapConserved)
    (.both (.atom .ancestorCapsConserved)
      (.both (.atom .revokedLineageBlocked)
        (.both (.atom .checkoutTermsBound)
          (.atom .revisionAndClockValid))))

def commerceAtomMeaning (atom : CommerceAtom) (call : CommerceDispatchCall)
    (result : Option SharedBudget) : Prop :=
  match result with
  | none => True
  | some next =>
      match atom with
      | .rootCapConserved =>
          next.spentMinor ≤ next.root.totalCap
      | .ancestorCapsConserved =>
          match call.event with
          | .reserve _ steps _ _ =>
              let lineage := call.state.root :: steps.map (·.child)
              ∀ m ∈ lineage, next.spentUnder m.mandateId ≤ m.totalCap
          | _ => True
      | .revokedLineageBlocked =>
          match call.event with
          | .reserve _ steps _ _ =>
              let ids := call.state.root.mandateId :: steps.map (·.child.mandateId)
              ∀ id ∈ ids, !call.state.revokedMandateIds.contains id = true
          | _ => True
      | .checkoutTermsBound =>
          match call.event with
          | .reserve _ _ offer purchase => purchase.terms = offer.terms
          | _ => True
      | .revisionAndClockValid =>
          match call.event with
          | .reserve expectedRev steps offer _ =>
              let lineage := call.state.root :: steps.map (·.child)
              expectedRev = call.state.revision ∧
              next.revision = call.state.revision + 1 ∧
              call.state.now < offer.expiresAt ∧
              (∀ m ∈ lineage, call.state.now < m.expiresAt)
          | _ => call.state.revision < next.revision

instance commerceAtomDecidable (atom : CommerceAtom) (call : CommerceDispatchCall)
    (result : Option SharedBudget) : Decidable (commerceAtomMeaning atom call result) := by
  cases result with
  | none => exact isTrue trivial
  | some next =>
      cases atom <;> unfold commerceAtomMeaning
      · infer_instance
      · cases call.event <;> infer_instance
      · cases call.event <;> infer_instance
      · cases call.event <;> infer_instance
      · cases call.event <;> infer_instance

def commerceContract :
    DeclarativeMetadata.Contract CommerceAtom CommerceDispatchCall (Option SharedBudget) where
  input :=
    { name := "root-cap-invariant-holds"
      holds := fun call => call.state.spentMinor ≤ call.state.root.totalCap
      decide := fun _ => inferInstance }
  output :=
    { name := "optional-shared-budget"
      holds := fun _ => True
      decide := fun _ => inferInstance }
  meaning := commerceAtomMeaning
  decide := commerceAtomDecidable
  rule := commerceRule

def invokeCommerceChecked (dispatcher : CommerceMultimethod) (call : CommerceDispatchCall) :
    Except (Failure MultimethodError)
      (Invocation commerceContract dispatcher.call call) :=
  commerceContract.invoke dispatcher.call call

theorem invokeCommerceChecked_guarantees
    (dispatcher : CommerceMultimethod) (call : CommerceDispatchCall)
    (receipt : Invocation commerceContract dispatcher.call call) :
    commerceAtomMeaning .rootCapConserved call receipt.result ∧
    commerceAtomMeaning .ancestorCapsConserved call receipt.result ∧
    commerceAtomMeaning .revokedLineageBlocked call receipt.result ∧
    commerceAtomMeaning .checkoutTermsBound call receipt.result ∧
    commerceAtomMeaning .revisionAndClockValid call receipt.result := by
  have h := receipt.logic
  simp only [commerceContract, commerceRule, Formula.Holds] at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-! ## 6. Single-Source Quint / TLC Projection -/

def commerceQntSpec : QntSpec :=
  QntSpec.stack
    [ projectThreatInvariants
        [ ("root_cap_exceeded",
            QntExpr.gt (.var "rootSpent") (.var "rootCap"))
        , ("parent_cap_exceeded",
            QntExpr.gt (.var "parentSpent") (.var "parentCap"))
        , ("revoked_ancestor_spent",
            QntExpr.and (.var "parentRevoked") (QntExpr.gt (.var "postRevokeSpend") (.int 0))) ]
    , QntSpec.addActions
        [ { name := "grandchildReserve"
            guards :=
              [ QntExpr.not (.var "parentRevoked")
              , QntExpr.le (QntExpr.add (.var "rootSpent") (.int 40)) (.var "rootCap")
              , QntExpr.le (QntExpr.add (.var "parentSpent") (.int 40)) (.var "parentCap") ]
            updates :=
              [ ("rootSpent", QntExpr.add (.var "rootSpent") (.int 40))
              , ("parentSpent", QntExpr.add (.var "parentSpent") (.int 40))
              , ("revision", QntExpr.add (.var "revision") (.int 1)) ] }
        , { name := "revokeParent"
            guards := [ QntExpr.not (.var "parentRevoked") ]
            updates :=
              [ ("parentRevoked", .bool true)
              , ("revision", QntExpr.add (.var "revision") (.int 1)) ] } ]
    , QntSpec.addVars
        [ { name := "rootCap", ty := .int, init := .int 100 }
        , { name := "parentCap", ty := .int, init := .int 60 }
        , { name := "rootSpent", ty := .int, init := .int 0 }
        , { name := "parentSpent", ty := .int, init := .int 0 }
        , { name := "parentRevoked", ty := .bool, init := .bool false }
        , { name := "postRevokeSpend", ty := .int, init := .int 0 }
        , { name := "revision", ty := .int, init := .int 0 } ]
    ] (QntSpec.empty "agentic_delegated_commerce")

theorem commerceQntSpec_frames_untouched_slots :
    ∀ act ∈ commerceQntSpec.actions, ∀ v ∈ commerceQntSpec.vars,
      v.name ∈ act.updatedVars ∨ v.name ∈ commerceQntSpec.frameVars act := by
  intro act _ v hv
  exact frameVars_cover_all_vars commerceQntSpec act v hv

def commerceTlcOrchestratorConfig : OrchestratorConfig :=
  { enableZeroCli := true
    preferRustFuzz := false
    enableTlcEscalation := true
    enableApalacheEscalation := false
    stopOnFirstViolation := true
    maxSamples := 400
    maxSteps := 12
    seed := 42 }

def commerceQntSource : String :=
  commerceQntSpec.emitModule

/-! ## 7. Constructive Kernel Safety Theorems (`0 sorryAx`, `0 native_decide`, `0 Classical.choice`) -/

theorem hardenedReserve_preserves_rootCap
    (policy : CommercePolicy) (state next : SharedBudget)
    (rev : Nat) (steps : List Delegation) (offer : MerchantOffer) (purchase : Purchase)
    (h : hardenedReserve policy state rev steps offer purchase = some next) :
    next.spentMinor ≤ state.root.totalCap := by
  unfold hardenedReserve at h
  split at h
  · exact sharedReservationPreservesRootCap state next rev steps offer purchase h
  · cases h

theorem hardenedReserve_blocks_stale_revision
    (policy : CommercePolicy) (state : SharedBudget)
    (rev : Nat) (steps : List Delegation) (offer : MerchantOffer) (purchase : Purchase)
    (hStale : rev ≠ state.revision) :
    hardenedReserve policy state rev steps offer purchase = none := by
  unfold hardenedReserve
  split
  · exact sharedStaleRevisionCannotReserve state rev steps offer purchase hStale
  · rfl

theorem hardenedReserve_advances_revision
    (policy : CommercePolicy) (state next : SharedBudget)
    (rev : Nat) (steps : List Delegation) (offer : MerchantOffer) (purchase : Purchase)
    (h : hardenedReserve policy state rev steps offer purchase = some next) :
    next.revision = state.revision + 1 := by
  unfold hardenedReserve at h
  split at h
  · exact sharedReservationAdvancesRevision state next rev steps offer purchase h
  · cases h

theorem hardenedReserve_blocks_excess_depth
    (policy : CommercePolicy) (state : SharedBudget)
    (rev : Nat) (steps : List Delegation) (offer : MerchantOffer) (purchase : Purchase)
    (hDeep : policy.maxDelegationDepth < steps.length) :
    hardenedReserve policy state rev steps offer purchase = none := by
  unfold hardenedReserve
  have hNotLe : ¬ (steps.length ≤ policy.maxDelegationDepth) := by omega
  simp [hNotLe]

end VerticalPooSpec.AgenticAI.Commerce.DelegatedCommerceMop
