import VerticalPooSpec.AgenticAI.Commerce.DelegatedCommerceMop
import LeanPoo.Business.Quantitative
import LeanPoo.Challenge.Audit
import LeanPoo.Challenge.Quantitative
import LeanPoo.Challenge.JsonSchedule
import Lean.Data.Json

/-!
Production Agentic AI Commerce Multi-Hop Delegation Vulnerability Audit Fixture
(Scheme-Style POO Objects + ObjectContract + CLOS/Scheme MOP + `LeanPoo.Business`
Refutation + Quint/TLC Projection + Scheme Landing Callsite Guard).

Reproduces five real production agentic-commerce business-logic vulnerabilities
on realistic buggy MOP dispatchers, catches ALL FIVE automatically with
`commerceContract` (`Failure.logic`), formally refutes the multi-hop orphaned
grandchild spend design inside Lean's kernel via `refuteBusinessThreats`, and
verifies hardened `:around` MOP + kernel defenses + non-vacuous 2-hop checkout.

Strictly isolated inside `Productions/`: zero `Examples/` or `Tests/` imports.
-/

namespace VerticalPooSpec.Production.AgenticAI.CommerceAuditFixture

open Cedar.Spec
open LeanPoo.Object
open LeanPoo.Object.MethodCombination
open LeanPoo.Functional.DeclarativeMetadata
open LeanPoo.Proof
open LeanPoo.Business
open LeanPoo.Business.Syntax
open LeanPoo.Quint
open LeanPoo.Quint.Orchestrator
open LeanPoo.Verification
open VerticalPooSpec.AgenticAI.Commerce
open VerticalPooSpec.AgenticAI.Commerce.DelegatedCommerceMop

/-! ## 1. Scheme-Style Prototype Hierarchy & ObjectContract Gate -/

def grandchildTier : AgentTier :=
  { precedence := ["grandchild-agent", "delegated-agent", "commerce-agent"] }

def baseCommerceProfile? :=
  defineCommerceProfile "BaseCommerceAgent" "commerce-agent" ["commerce-agent"] 1 true true

def grandchildCommerceProfile? :=
  baseCommerceProfile?.bind fun base =>
    extendCommerceProfileForTier base "GrandchildCommerceAgent" "grandchild-agent"
      grandchildTier.precedence 2

def unsafeNoCapsProfile? :=
  grandchildCommerceProfile?.bind fun gc =>
    extendCommerceProfileDisableCaps gc "UnsafeNoSharedCaps"

def commercePolicy : CommercePolicy :=
  { maxDelegationDepth := 2
    enforceSharedAncestorCaps := true
    requireCheckoutBinding := true }

/-! ## 2. Production 2-Hop Agentic Delegation Fixture -/

private def uid (kind name : String) : EntityUID := ⟨⟨kind, []⟩, name⟩

def rootMandate : Mandate :=
  { mandateId := "mandate-root-2026"
    principal := uid "Account" "corp-travel-01"
    agentId := "agent-root-orchestrator"
    agentPublicKey := "pk-root-ed25519-01"
    allowedMerchants := ["airline-cathay", "hotel-peninsula"]
    allowedProducts := ["economy-flight", "business-hotel"]
    asset := "HKD"
    perPurchaseCap := 10000
    totalCap := 15000
    policyEpoch := 4
    expiresAt := 1000
    verified := true }

def parentMandate : Mandate :=
  { mandateId := "mandate-parent-travel"
    principal := uid "Account" "corp-travel-01"
    agentId := "agent-parent-travel"
    agentPublicKey := "pk-parent-ed25519-02"
    allowedMerchants := ["airline-cathay", "hotel-peninsula"]
    allowedProducts := ["economy-flight", "business-hotel"]
    asset := "HKD"
    perPurchaseCap := 6000
    totalCap := 8000
    policyEpoch := 4
    expiresAt := 900
    verified := true }

def grandchildMandate : Mandate :=
  { mandateId := "mandate-grandchild-flight"
    principal := uid "Account" "corp-travel-01"
    agentId := "agent-grandchild-flight"
    agentPublicKey := "pk-grandchild-ed25519-03"
    allowedMerchants := ["airline-cathay"]
    allowedProducts := ["economy-flight"]
    asset := "HKD"
    perPurchaseCap := 5000
    totalCap := 5000
    policyEpoch := 4
    expiresAt := 800
    verified := true }

def hop1 : Delegation :=
  { issuerAgentId := rootMandate.agentId
    parent := rootMandate
    child := parentMandate
    verified := true }

def hop2 : Delegation :=
  { issuerAgentId := parentMandate.agentId
    parent := parentMandate
    child := grandchildMandate
    verified := true }

def twoHopSteps : List Delegation := [hop1, hop2]

def flightTerms1 : PurchaseTerms :=
  { merchantId := "airline-cathay"
    productId := "economy-flight"
    offerId := "offer-cx-001"
    checkoutCommitment := "sha256:checkout-cx-001"
    amountMinor := 4500
    asset := "HKD" }

def flightOffer1 : MerchantOffer :=
  { terms := flightTerms1, expiresAt := 750, verified := true }

def flightPurchase1 : Purchase :=
  { purchaseId := "purch-cx-001"
    mandateId := grandchildMandate.mandateId
    agentId := grandchildMandate.agentId
    terms := flightTerms1 }

def flightTerms2 : PurchaseTerms :=
  { merchantId := "airline-cathay"
    productId := "economy-flight"
    offerId := "offer-cx-002"
    checkoutCommitment := "sha256:checkout-cx-002"
    amountMinor := 4500
    asset := "HKD" }

def flightOffer2 : MerchantOffer :=
  { terms := flightTerms2, expiresAt := 750, verified := true }

def flightPurchase2 : Purchase :=
  { purchaseId := "purch-cx-002"
    mandateId := grandchildMandate.mandateId
    agentId := grandchildMandate.agentId
    terms := flightTerms2 }

def tamperedPurchase : Purchase :=
  { purchaseId := "purch-cx-tampered"
    mandateId := grandchildMandate.mandateId
    agentId := grandchildMandate.agentId
    terms := { flightTerms1 with
      merchantId := "evil-merchant"
      checkoutCommitment := "sha256:checkout-tampered" } }

def initialBudget : SharedBudget :=
  { root := rootMandate
    now := 500
    reservations := []
    revokedMandateIds := []
    revision := 0 }

def afterFirstPurchase : SharedBudget :=
  stepCommerce commercePolicy initialBudget
    (.reserve 0 twoHopSteps flightOffer1 flightPurchase1)

def afterParentRevoked : SharedBudget :=
  stepCommerce commercePolicy initialBudget (.revoke parentMandate.mandateId)

def expiredClockBudget : SharedBudget :=
  { initialBudget with now := 850 }

private def mkCall (state : SharedBudget) (event : CommerceEvent) : CommerceDispatchCall :=
  { tier := grandchildTier, policy := commercePolicy, state, event }

private def buildCommerceMop
    (edit : Multimethod.Edit CommerceDispatchCall CommerceMethod (Option SharedBudget) Unit) :
    CommerceMultimethod :=
  (emptyCommerceDispatcher.build edit).toOption.getD emptyCommerceDispatcher

def hardenedCommerceDispatcher : CommerceMultimethod :=
  hardenedCommerceDispatcher?.toOption.getD emptyCommerceDispatcher

/-! ## 3. Five Realistic Buggy CLOS/Scheme MOP Dispatchers -/

/-- **COMMERCE-01 (Grandchild Sub-Budget Splitting Exceeds Parent Cap)**:
checks only `amountMinor ≤ grandchild.perPurchaseCap` and `rootCap`, ignoring
`parentMandate.totalCap` (`4500 + 4500 = 9000 > 8000`)! -/
def buggyMop1IgnoresParentCap : CommerceMultimethod :=
  buildCommerceMop do
    MOP.defprimary (MOP.on2 "grandchild-agent" "reserve-purchase") fun _ call =>
      match call.event with
      | .reserve rev steps _ purchase =>
          if rev == call.state.revision &&
              call.state.spentMinor + purchase.terms.amountMinor ≤ call.state.root.totalCap then
            let lineage := call.state.root :: steps.map (·.child)
            some { call.state with
              reservations := { lineage, purchase } :: call.state.reservations
              revision := call.state.revision + 1 }
          else none
      | _ => none

def call1ParentCapOverflow : CommerceDispatchCall :=
  mkCall afterFirstPurchase (.reserve 1 twoHopSteps flightOffer2 flightPurchase2)

/-- **COMMERCE-02 (Orphaned Grandchild Spends After Parent Revocation)**:
checks only whether the leaf `grandchildMandate` is revoked, missing `parentMandate`! -/
def buggyMop2OrphanedGrandchild : CommerceMultimethod :=
  buildCommerceMop do
    MOP.defprimary (MOP.on2 "grandchild-agent" "reserve-purchase") fun _ call =>
      match call.event with
      | .reserve rev steps _ purchase =>
          if rev == call.state.revision &&
              !call.state.revokedMandateIds.contains purchase.mandateId then
            let lineage := call.state.root :: steps.map (·.child)
            some { call.state with
              reservations := { lineage, purchase } :: call.state.reservations
              revision := call.state.revision + 1 }
          else none
      | _ => none

def call2OrphanedGrandchild : CommerceDispatchCall :=
  mkCall afterParentRevoked (.reserve 1 twoHopSteps flightOffer1 flightPurchase1)

/-- **COMMERCE-03 (Checkout-Commitment / Merchant Substitution)**:
accepts `purchase` without verifying `purchase.terms == offer.terms`. -/
def buggyMop3CheckoutSubstitution : CommerceMultimethod :=
  buildCommerceMop do
    MOP.defprimary (MOP.on2 "grandchild-agent" "reserve-purchase") fun _ call =>
      match call.event with
      | .reserve rev steps _ purchase =>
          if rev == call.state.revision then
            let lineage := call.state.root :: steps.map (·.child)
            some { call.state with
              reservations := { lineage, purchase } :: call.state.reservations
              revision := call.state.revision + 1 }
          else none
      | _ => none

def call3CheckoutSubstitution : CommerceDispatchCall :=
  mkCall initialBudget (.reserve 0 twoHopSteps flightOffer1 tamperedPurchase)

/-- **COMMERCE-04 (Stale-Revision TOCTOU Double-Spend)**:
ignores `expectedRevision` compare-and-swap, accepting stale revision `0` on revision `1`. -/
def buggyMop4StaleRevision : CommerceMultimethod :=
  buildCommerceMop do
    MOP.defprimary (MOP.on2 "grandchild-agent" "reserve-purchase") fun _ call =>
      match call.event with
      | .reserve _ steps _ purchase =>
          let lineage := call.state.root :: steps.map (·.child)
          some { call.state with
            reservations := { lineage, purchase } :: call.state.reservations
            revision := call.state.revision + 1 }
      | _ => none

def call4StaleRevision : CommerceDispatchCall :=
  mkCall afterFirstPurchase (.reserve 0 twoHopSteps flightOffer2 flightPurchase2)

/-- **COMMERCE-05 (Expired Grandchild Mandate Bypass)**:
checks `now < root.expiresAt` (`850 < 1000`) while ignoring `grandchild.expiresAt = 800`. -/
def buggyMop5ExpiredLeaf : CommerceMultimethod :=
  buildCommerceMop do
    MOP.defprimary (MOP.on2 "grandchild-agent" "reserve-purchase") fun _ call =>
      match call.event with
      | .reserve rev steps _ purchase =>
          if rev == call.state.revision && call.state.now < call.state.root.expiresAt then
            let lineage := call.state.root :: steps.map (·.child)
            some { call.state with
              reservations := { lineage, purchase } :: call.state.reservations
              revision := call.state.revision + 1 }
          else none
      | _ => none

def call5ExpiredLeaf : CommerceDispatchCall :=
  mkCall expiredClockBudget (.reserve 0 twoHopSteps flightOffer1 flightPurchase1)

/-! ## 4. Constructive Kernel Design Refutation (`LeanPoo.Business.refuteBusinessThreats`) -/

structure OrphanAbstractState where
  delegated : Bool
  parentRevoked : Bool
  leafRevoked : Bool
  orphanSpent : Bool
  deriving DecidableEq, Repr

inductive OrphanAction where
  | delegateGrandchild
  | revokeParent
  | buggyLeafSpend
  deriving DecidableEq, Repr

def buggyOrphanStep (s : OrphanAbstractState) : OrphanAction → Option OrphanAbstractState
  | .delegateGrandchild =>
      if !s.delegated then some { s with delegated := true } else none
  | .revokeParent =>
      if s.delegated && !s.parentRevoked then some { s with parentRevoked := true } else none
  | .buggyLeafSpend =>
      -- Design flaw: checks only `!s.leafRevoked`, ignoring `s.parentRevoked`!
      if s.delegated && !s.leafRevoked && !s.orphanSpent then
        some { s with orphanSpent := s.parentRevoked }
      else none

def buggyOrphanSpec : BusinessSpec OrphanAbstractState OrphanAction where
  name := "buggy-orphan-delegation"
  protocol :=
    { inv := fun _ => True
      authorized := fun _ _ => True
      transition := fun s a s' => buggyOrphanStep s a = some s'
      step_sound := fun _ _ _ _ _ _ => trivial }
  threats :=
    [ threat_query "orphan-grandchild-spend" (s : OrphanAbstractState)
        severity: "critical"
        ?- s.orphanSpent ]

def orphanInitState : OrphanAbstractState :=
  { delegated := false, parentRevoked := false, leafRevoked := false, orphanSpent := false }

def orphanAllStates : List OrphanAbstractState :=
  [false, true].flatMap fun d =>
  [false, true].flatMap fun p =>
  [false, true].flatMap fun l =>
  [false, true].map fun o =>
    { delegated := d, parentRevoked := p, leafRevoked := l, orphanSpent := o }

def orphanStepFn (s : OrphanAbstractState) : List (OrphanAction × OrphanAbstractState) :=
  ([.delegateGrandchild, .revokeParent, .buggyLeafSpend] : List OrphanAction).filterMap fun a =>
    (buggyOrphanStep s a).map fun s' => (a, s')

def orphanBackwardSys : BackwardSystem OrphanAbstractState OrphanAction where
  isInit := fun s => s == orphanInitState
  stepRel := fun s a s' => (a, s') ∈ orphanStepFn s
  predecessors := forwardPredecessors orphanAllStates orphanStepFn
  pred_sound := fun s' a s hMem =>
    forwardPredecessors_sound orphanAllStates orphanStepFn s' a s hMem

def expectedOrphanAttackTrace : AttackTrace OrphanAbstractState OrphanAction :=
  { initial := orphanInitState
    steps :=
      [ (.delegateGrandchild, { delegated := true, parentRevoked := false, leafRevoked := false, orphanSpent := false })
      , (.revokeParent, { delegated := true, parentRevoked := true, leafRevoked := false, orphanSpent := false })
      , (.buggyLeafSpend, { delegated := true, parentRevoked := true, leafRevoked := false, orphanSpent := true }) ] }

/-- **Kernel Formal Refutation**: `refuteBusinessThreats` automatically synthesizes
the 3-step orphaned-delegation exploit (`delegateGrandchild → revokeParent → buggyLeafSpend`)
and disproves safety of the buggy design inside Lean's kernel! -/
theorem buggy_orphan_delegation_refuted_in_kernel :
    ¬ (∀ s, Reachable orphanBackwardSys.isInit orphanBackwardSys.stepRel s →
        buggyOrphanSpec.anyThreatActive s = false) :=
  refuteBusinessThreats_disproves_safety
    buggyOrphanSpec orphanBackwardSys orphanAllStates 4 64
    expectedOrphanAttackTrace (by decide)

/-! ## 5. Formal-to-Scheme Callsite Guard Verification -/

def schemeCommerceReserveGuard : CallsiteGuardSpec :=
  { calleeTokens := ["(shared-budget-ref"]
    guardTokens := ["lineage-active?"]
    windowLines := 3 }

def buggySchemeCommerceSnippet : String :=
  "(def (dispatch-grandchild-reserve req offer purchase)\n  (def budget (shared-budget-ref req))\n  (reserve-purchase! budget offer purchase))"

def hardenedSchemeCommerceSnippet : String :=
  "(def (dispatch-grandchild-reserve req offer purchase)\n  (def budget (shared-budget-ref req))\n  (unless (lineage-active? budget purchase) (error \"revoked ancestor\"))\n  (reserve-purchase! budget offer purchase))"

/-! ## 6. Differential Checks, Kernel Defenses & Non-Vacuity -/

def commerceDispatchedSome (d : CommerceMultimethod) (call : CommerceDispatchCall) : Bool :=
  match d.call call with
  | .ok (some _, _) => true
  | _ => false

def commerceContractCaughtLogic (d : CommerceMultimethod) (call : CommerceDispatchCall) : Bool :=
  match invokeCommerceChecked d call with
  | .error .logic => true
  | _ => false

def commerceContractAccepted (d : CommerceMultimethod) (call : CommerceDispatchCall) : Bool :=
  match invokeCommerceChecked d call with
  | .ok _ => true
  | _ => false

def legitimateGrandchildCall : CommerceDispatchCall :=
  mkCall initialBudget (.reserve 0 twoHopSteps flightOffer1 flightPurchase1)

theorem defense_stale_revision_blocked_in_kernel :
    hardenedReserve commercePolicy afterFirstPurchase 0 twoHopSteps flightOffer2 flightPurchase2 = none :=
  hardenedReserve_blocks_stale_revision commercePolicy afterFirstPurchase 0 twoHopSteps
    flightOffer2 flightPurchase2 (by decide)

theorem legitimate_two_hop_purchase_succeeds :
    afterFirstPurchase.spentMinor = 4500 ∧
    afterFirstPurchase.revision = 1 ∧
    afterFirstPurchase.spentUnder parentMandate.mandateId = 4500 := by
  decide

/-! ## 7. Structured `Lean.Json` Audit Report -/

structure CommerceVulnCheck where
  id : String
  vulnerabilityClass : String
  buggyMopExploitable : Bool
  contractCaughtBuggyMop : Bool
  hardenedMopBlocked : Bool
  hardenedContractAccepted : Bool
  deriving DecidableEq, Repr

def commerceVulnerabilityReport : List CommerceVulnCheck :=
  [ { id := "COMMERCE-01"
      vulnerabilityClass := "grandchild-sub-budget-parent-cap-overflow"
      buggyMopExploitable := commerceDispatchedSome buggyMop1IgnoresParentCap call1ParentCapOverflow
      contractCaughtBuggyMop := commerceContractCaughtLogic buggyMop1IgnoresParentCap call1ParentCapOverflow
      hardenedMopBlocked := !commerceDispatchedSome hardenedCommerceDispatcher call1ParentCapOverflow
      hardenedContractAccepted := commerceContractAccepted hardenedCommerceDispatcher call1ParentCapOverflow }
  , { id := "COMMERCE-02"
      vulnerabilityClass := "orphaned-grandchild-spend-after-parent-revocation"
      buggyMopExploitable := commerceDispatchedSome buggyMop2OrphanedGrandchild call2OrphanedGrandchild
      contractCaughtBuggyMop := commerceContractCaughtLogic buggyMop2OrphanedGrandchild call2OrphanedGrandchild
      hardenedMopBlocked := !commerceDispatchedSome hardenedCommerceDispatcher call2OrphanedGrandchild
      hardenedContractAccepted := commerceContractAccepted hardenedCommerceDispatcher call2OrphanedGrandchild }
  , { id := "COMMERCE-03"
      vulnerabilityClass := "checkout-commitment-merchant-substitution"
      buggyMopExploitable := commerceDispatchedSome buggyMop3CheckoutSubstitution call3CheckoutSubstitution
      contractCaughtBuggyMop := commerceContractCaughtLogic buggyMop3CheckoutSubstitution call3CheckoutSubstitution
      hardenedMopBlocked := !commerceDispatchedSome hardenedCommerceDispatcher call3CheckoutSubstitution
      hardenedContractAccepted := commerceContractAccepted hardenedCommerceDispatcher call3CheckoutSubstitution }
  , { id := "COMMERCE-04"
      vulnerabilityClass := "stale-revision-toctou-double-spend"
      buggyMopExploitable := commerceDispatchedSome buggyMop4StaleRevision call4StaleRevision
      contractCaughtBuggyMop := commerceContractCaughtLogic buggyMop4StaleRevision call4StaleRevision
      hardenedMopBlocked := !commerceDispatchedSome hardenedCommerceDispatcher call4StaleRevision
      hardenedContractAccepted := commerceContractAccepted hardenedCommerceDispatcher call4StaleRevision }
  , { id := "COMMERCE-05"
      vulnerabilityClass := "expired-leaf-mandate-bypass"
      buggyMopExploitable := commerceDispatchedSome buggyMop5ExpiredLeaf call5ExpiredLeaf
      contractCaughtBuggyMop := commerceContractCaughtLogic buggyMop5ExpiredLeaf call5ExpiredLeaf
      hardenedMopBlocked := !commerceDispatchedSome hardenedCommerceDispatcher call5ExpiredLeaf
      hardenedContractAccepted := commerceContractAccepted hardenedCommerceDispatcher call5ExpiredLeaf }
  ]

def commerceProfileContractOk : Bool :=
  match grandchildCommerceProfile?, unsafeNoCapsProfile? with
  | .ok good, .ok bad =>
      (commerceProfilePolicy? good == some commercePolicy) &&
      (commerceProfilePolicy? bad == none) &&
      !(commerceProfileIssues bad).isEmpty
  | _, _ => false

def commerceAuditReportJson : Lean.Json :=
  Lean.Json.mkObj
    [ ("profile", Lean.toJson "agentic-ai/delegated-commerce-mop-business-quint-audit")
    , ("format_version", Lean.toJson (1 : Nat))
    , ("poo_object_contract_verified", Lean.toJson commerceProfileContractOk)
    , ("backward_refutation_disproved_orphan_delegation",
        Lean.toJson (refuteBusinessThreats buggyOrphanSpec orphanBackwardSys
          orphanAllStates 4 64 == .refuted expectedOrphanAttackTrace))
    , ("quint_module", Lean.toJson commerceQntSpec.moduleName)
    , ("quint_source_nonempty", Lean.toJson (!commerceQntSource.isEmpty))
    , ("quint_tlc_orchestrator", Lean.toJson commerceTlcOrchestratorConfig)
    , ("scheme_callsite_guard_verified",
        Lean.toJson (!(evalCallsiteGuardOnText schemeCommerceReserveGuard buggySchemeCommerceSnippet).isEmpty &&
                     (evalCallsiteGuardOnText schemeCommerceReserveGuard hardenedSchemeCommerceSnippet).isEmpty))
    , ("legitimate_two_hop_mop_accepted",
        Lean.toJson (commerceDispatchedSome hardenedCommerceDispatcher legitimateGrandchildCall &&
                     commerceContractAccepted hardenedCommerceDispatcher legitimateGrandchildCall))
    , ("all_five_vulnerabilities_reproduced_caught_and_mitigated",
        Lean.toJson (commerceVulnerabilityReport.all fun c =>
          c.buggyMopExploitable && c.contractCaughtBuggyMop &&
          c.hardenedMopBlocked && c.hardenedContractAccepted))
    , ("checks", Lean.toJson (commerceVulnerabilityReport.map fun c =>
        Lean.Json.mkObj
          [ ("id", Lean.toJson c.id)
          , ("vulnerability_class", Lean.toJson c.vulnerabilityClass)
          , ("buggy_mop_exploitable", Lean.toJson c.buggyMopExploitable)
          , ("contract_caught_buggy_mop", Lean.toJson c.contractCaughtBuggyMop)
          , ("hardened_mop_blocked", Lean.toJson c.hardenedMopBlocked)
          , ("hardened_contract_accepted", Lean.toJson c.hardenedContractAccepted)
          ]))
    ]

/-! ## 8. Top-Level `LeanPoo.Challenge` Anti-Translator Audit Pipeline -/

def safeOrphanStepFn (s : OrphanAbstractState) : List (OrphanAction × OrphanAbstractState) :=
  ([.delegateGrandchild, .revokeParent] : List OrphanAction).filterMap fun a =>
    (buggyOrphanStep s a).map fun s' => (a, s')

def safeOrphanBackwardSys : BackwardSystem OrphanAbstractState OrphanAction where
  isInit := fun s => s == orphanInitState
  stepRel := fun s a s' => (a, s') ∈ safeOrphanStepFn s
  predecessors := forwardPredecessors orphanAllStates safeOrphanStepFn
  pred_sound := fun s' a s hMem =>
    forwardPredecessors_sound orphanAllStates safeOrphanStepFn s' a s hMem

def commerceChallengeTarget : LeanPoo.Challenge.Target :=
  { name := "production-agentic-ai-delegated-commerce"
    positiveWitnesses :=
      [ ("two-hop-grandchild-mop-checkout",
          commerceDispatchedSome hardenedCommerceDispatcher legitimateGrandchildCall &&
          commerceContractAccepted hardenedCommerceDispatcher legitimateGrandchildCall) ]
    backwardProbes :=
      [ LeanPoo.Challenge.BackwardProbe.ofBusinessSpec
          "hardened-delegation-chain-revocation" buggyOrphanSpec safeOrphanBackwardSys orphanAllStates
          (fun tr => Lean.Json.mkObj [("steps", Lean.toJson tr.length)]) ]
    mutants := commerceVulnerabilityReport.map fun c =>
      { name := c.vulnerabilityClass
        mandatory := true
        killed := c.buggyMopExploitable && c.contractCaughtBuggyMop && c.hardenedMopBlocked }
    relationalProbes :=
      [ ("delegation-chain-revocation-monotonicity", none) ]
    differentialProbes :=
      [ ("hardened-commerce-mop-vs-contract",
          if commerceContractAccepted hardenedCommerceDispatcher legitimateGrandchildCall then none
          else some (Lean.Json.mkObj [("mismatch", .str "hardened-commerce-contract-rejected-legit")])) ]
    quintSpec? := some commerceQntSpec
    hostGuards :=
      [ { label := "scheme-commerce-reserve-guard"
          spec := schemeCommerceReserveGuard
          sourceText := hardenedSchemeCommerceSnippet
          filePath := "scheme/commerce-reserve.ss" } ] }

def commerceTranslatorTrapTarget : LeanPoo.Challenge.Target :=
  { commerceChallengeTarget with mutants := [] }

def commerceBuggyHostTarget : LeanPoo.Challenge.Target :=
  { commerceChallengeTarget with
    hostGuards :=
      [ { label := "scheme-commerce-reserve-guard"
          spec := schemeCommerceReserveGuard
          sourceText := buggySchemeCommerceSnippet
          filePath := "scheme/commerce-reserve.ss" } ] }

def commerceBuggyOrphanTarget : LeanPoo.Challenge.Target :=
  { commerceChallengeTarget with
    backwardProbes :=
      [ LeanPoo.Challenge.BackwardProbe.ofBusinessSpec
          "orphaned-grandchild-delegation" buggyOrphanSpec orphanBackwardSys orphanAllStates
          (fun tr => Lean.Json.mkObj [("steps", Lean.toJson tr.length)]) ] }

def commerceChallengeReport : LeanPoo.Challenge.Report :=
  LeanPoo.Challenge.fullAuditPipeline.run commerceChallengeTarget

def commerceTranslatorTrapReport : LeanPoo.Challenge.Report :=
  LeanPoo.Challenge.defaultPipeline.run commerceTranslatorTrapTarget

def commerceBuggyHostReport : LeanPoo.Challenge.Report :=
  LeanPoo.Challenge.fullAuditPipeline.run commerceBuggyHostTarget

def commerceBuggyOrphanReport : LeanPoo.Challenge.Report :=
  LeanPoo.Challenge.defaultPipeline.run commerceBuggyOrphanTarget

/-! ## 9. Quantitative Anti-Hardcoding, Anti-Defensive & Portable Aggressive Profile -/

/-- Unbounded `ParametricScaleLaw` for delegated commerce spending caps: proves
that across ANY unbounded root budget cap `cap > 0`, admitted purchases never
exceed `cap` while strictly distinguishing `cap = 500` from `cap = 5000`. -/
def commerceCapScaleLaw : LeanPoo.Business.ParametricScaleLaw Nat (Nat × Nat) Bool where
  name := "agentic-commerce-delegation-cap-scale"
  admissible := fun cap => cap > 0
  spec := fun cap (spent, req) => if spent > cap then false else decide (req ≤ cap - spent)
  invariantAt := fun cap => ∀ spent req,
    (if spent > cap then false else decide (req ≤ cap - spent)) = true → spent + req ≤ cap
  cfgLow := 500
  cfgHigh := 5000
  witnessInput := (200, 1000)
  cfgLow_admissible := by omega
  cfgHigh_admissible := by omega
  invariant_all_scales := by
    intro cap _ spent req hAdmit
    split at hAdmit
    · cases hAdmit
    · rename_i hNotGt
      simp only [decide_eq_true_eq] at hAdmit
      omega
  spec_responsive := by decide

/-- Unbounded `FailClosedFaultLaw` for delegated commerce authority checks:
revoked, stale-revision, or over-depth delegation calls MUST return `.error`
(ruling out any silent defensive fallback / default-permit wrapper), while
active in-depth, current-revision calls MUST return `.ok`. -/
def commerceDelegationFailClosedLaw :
    LeanPoo.Business.FailClosedFaultLaw (Bool × Bool × Nat × Nat) String Nat where
  name := "agentic-commerce-delegation-fail-closed"
  eval := fun (revoked, staleRev, depth, maxDepth) =>
    if revoked then .error "delegation-revoked"
    else if staleRev then .error "stale-revision"
    else if depth > maxDepth then .error "excess-delegation-depth"
    else .ok depth
  nominalDomain := fun (revoked, staleRev, depth, maxDepth) =>
    revoked = false ∧ staleRev = false ∧ depth ≤ maxDepth
  faultDomain := fun (revoked, staleRev, depth, maxDepth) =>
    revoked = true ∨ staleRev = true ∨ depth > maxDepth
  witnessNominal := (false, false, 2, 3)
  witnessFault := (true, false, 1, 3)
  witnessNominal_ok := by decide
  witnessFault_ok := Or.inl rfl
  nominal_succeeds := fun (revoked, staleRev, depth, maxDepth) ⟨hR, hS, hD⟩ => by
    have hNotGt : ¬ (depth > maxDepth) := by omega
    exact ⟨depth, by simp [hR, hS, hNotGt]⟩
  fault_fails_closed := fun (revoked, staleRev, depth, maxDepth) hF => by
    rcases hF with hR | hS | hD
    · exact ⟨"delegation-revoked", by simp [hR]⟩
    · by_cases hR : revoked = true
      · exact ⟨"delegation-revoked", by simp [hR]⟩
      · have hRf : revoked = false := by cases revoked <;> simp_all
        exact ⟨"stale-revision", by simp [hRf, hS]⟩
    · by_cases hR : revoked = true
      · exact ⟨"delegation-revoked", by simp [hR]⟩
      · have hRf : revoked = false := by cases revoked <;> simp_all
        by_cases hS : staleRev = true
        · exact ⟨"stale-revision", by simp [hRf, hS]⟩
        · have hSf : staleRev = false := by cases staleRev <;> simp_all
          exact ⟨"excess-delegation-depth", by simp [hRf, hSf, hD]⟩

def commerceAggressiveOverlay : Lean.Json :=
  Lean.Json.mkObj
    [ ("pipelineName", .str "agentic-commerce-quantitative-audit"),
      ("maxDepth", .num 12),
      ("maxExpanded", .num 512),
      ("prototypes+", .arr #[.str "aggressive-portable-profile"]),
      ("aggressiveSchedule", Lean.Json.mkObj
        [ ("profileName", .str "agentic-commerce-aggressive-portable"),
          ("boundedFloor", Lean.Json.mkObj
            [ ("minSimSamples", .num 1000),
              ("minSimSteps", .num 16),
              ("minScalePoints", .num 3),
              ("requireItfKernelReplay", .bool true) ]),
          ("unboundedFloor", Lean.Json.mkObj
            [ ("requireZeroSorry", .bool true),
              ("requireZeroNativeDecide", .bool true),
              ("requireParametricScale", .bool true),
              ("requireFailClosedFault", .bool true),
              ("minCegisRounds", .num 2) ]),
          ("actionBudgets", .arr #[
            Lean.Json.mkObj
              [ ("targetName", .str "hardened_commerce_reserve"),
                ("riskTier", .str "critical"),
                ("boundedScales", .arr #[.num 500, .num 2500, .num 5000, .num 50000]),
                ("simSamples", .num 4000),
                ("simSteps", .num 24),
                ("tlcDepth", .num 16),
                ("enableTlc", .bool true),
                ("faultMutantPack", .arr #[.str "orphan-delegation", .str "stale-revision-bypass", .str "hardcoded-cap-500"]),
                ("unboundedObligations", .arr #[.str "commerceCapScaleLaw", .str "commerceDelegationFailClosedLaw"]),
                ("cegisMaxRounds", .num 2) ]
          ]) ]) ]

def commerceQuantitativePipelineOk : Bool :=
  let reg := LeanPoo.Challenge.defaultScheduleRegistry
  let accepted :=
    match LeanPoo.Challenge.runJsonPrototypeChain LeanPoo.Challenge.fullAuditPipeline
        commerceChallengeTarget [commerceAggressiveOverlay] reg with
    | .ok rep => rep.overallPassed
    | .error _ => false
  let weakenedRejected :=
    !(LeanPoo.Challenge.applyJsonPrototypeChain LeanPoo.Challenge.fullAuditPipeline
        [commerceAggressiveOverlay, Lean.Json.mkObj [("requireMutantKill", .bool false)]] reg).isOk &&
    !(LeanPoo.Challenge.applyJsonPrototypeChain LeanPoo.Challenge.fullAuditPipeline
        [commerceAggressiveOverlay, Lean.Json.mkObj [("maxDepth", .num 1)]] reg).isOk
  accepted && weakenedRejected

end VerticalPooSpec.Production.AgenticAI.CommerceAuditFixture
