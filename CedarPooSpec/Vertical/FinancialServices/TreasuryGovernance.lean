import CedarPooSpec.Vertical.FinancialServices.PaymentOperation
import CedarPooSpec.Functional.ObjectProfile
import LeanPoo.Object.Dataflow
import LeanPoo.Object.Multimethod
import LeanPoo.Object.MultimethodCombination
import LeanPoo.Functional.DeclarativeMetadata
import LeanPoo.Functional.ObjectContract

/-!
Scheme-style Prototype-Oriented, MOP Multiple-Dispatch, and Contract-Governed
Financial Services Treasury Control (`TreasuryGovernance`).

Directly leverages four core `LeanPoo` architectural pillars inside the
financial-services vertical:

1. **Prototype Object System (`LeanPoo.Object.Dataflow`)**:
   Treasury rail policies are defined as composable POO prototype objects
   (`defineProfile`, `extendProfileForRail`) with reactive `derived` slots
   (`.quorumPolicy`) inheriting base security parameters without copy-paste.
2. **Object Contracts (`LeanPoo.Functional.ObjectContract` +
   `CedarPooSpec.Functional.ObjectProfile`)**:
   `profileContract` validates every treasury profile object structurally and
   semantically (`threshold ≥ 2`, `excludeProposer = true`, `skewBound > 0`),
   with kernel theorem `profilePolicy_requires_contract`.
3. **CLOS/Scheme-Style MOP Multiple Dispatch & Method Combination
   (`LeanPoo.Object.Multimethod.standard`, `MethodCombination.Contribution`,
   `DeclarativeMetadata.Declaration` & `install`)**:
   Dispatches treasury controls across a 2-dimensional C4 precedence tuple
   `(RailPrecedence × OperationPrecedence)` where `:around` security combinators
   wrap rail-specific `:primary` methods—structurally blocking freeze bypass,
   duplicate-signer quorum inflation, proposer collusion, skew-window release,
   and post-pivot cancellation across every rail specialization.
4. **Dependent Execution Contracts (`LeanPoo.Functional.DeclarativeMetadata.Contract`,
   `Formula`, `Contract.invoke`, `Invocation`)**:
   `treasuryContract` wraps `Multimethod.call` with a decidable relational
   `Formula` over pre- and post-states, catching buggy MOP method combinations with
   `Failure.logic` and returning proof-carrying `Invocation` receipts for
   hardened dispatchers.
-/

namespace CedarPooSpec.Vertical.FinancialServices.TreasuryGovernance

open LeanPoo.Object
open LeanPoo.Object.Dataflow (Expr)
open LeanPoo.Object.Dataflow.Builder
open LeanPoo.Object.MethodCombination
open LeanPoo.Functional
open LeanPoo.Functional.DeclarativeMetadata

/-! ## 1. Core Domain Types & Hardened Pure Transitions -/

/-- Weighted signer authority bound to a treasury approval role. -/
structure Signer where
  id : String
  weight : Nat
  deriving DecidableEq, Repr

/-- Cumulative weight of an approval bundle. -/
def totalSignerWeight : List Signer → Nat
  | [] => 0
  | s :: rest => s.weight + totalSignerWeight rest

/-- Distinctness predicate over signer IDs (`Nodup`). -/
def distinctSignerIds (signers : List Signer) : Prop :=
  (signers.map Signer.id).Nodup

/-- Decidable check for `distinctSignerIds`. -/
def distinctSignerIdsBool (signers : List Signer) : Bool :=
  decide (signers.map Signer.id).Nodup

/-- Three-phase treasury settlement lifecycle around the irreversible wire pivot. -/
inductive SettlementPhase where
  | idle
  | held
  | wireReleased
  | settled
  | cancelled
  deriving DecidableEq, Repr

/-- Whether a treasury wire has crossed its irreversible external pivot. -/
def SettlementPhase.isPostPivot : SettlementPhase → Bool
  | .wireReleased | .settled => true
  | .idle | .held | .cancelled => false

/-- Reusable treasury quorum policy derived from a POO `ProfileObject`. -/
structure QuorumPolicy where
  threshold : Nat
  excludeProposer : Bool := true
  deriving DecidableEq, Repr

/-- Authoritative treasury state persisted atomically by the Host. -/
structure TreasuryState where
  localNow : Nat
  authNow : Nat
  skewBound : Nat
  frozen : Bool
  revokedSigners : List String
  usedNonces : List String
  phase : SettlementPhase
  heldMinor : Nat
  activePayment : Option PaymentOperation
  auditCount : Nat
  deriving DecidableEq, Repr

/-- Live clock/telemetry snapshot supplied during failover or recovery. -/
structure LiveTelemetry where
  localNow : Nat
  authNow : Nat
  frozenHint : Bool
  deriving DecidableEq, Repr

/-- Valid physical clock skew envelope (`|localNow - authNow| ≤ skewBound`). -/
def clockWithinSkew (localNow authNow skewBound : Nat) : Prop :=
  localNow ≤ authNow + skewBound ∧ authNow ≤ localNow + skewBound

instance (localNow authNow skewBound : Nat) :
    Decidable (clockWithinSkew localNow authNow skewBound) := by
  unfold clockWithinSkew
  infer_instance

/-- Boolean check for `clockWithinSkew`. -/
def clockWithinSkewBool (localNow authNow skewBound : Nat) : Bool :=
  decide (clockWithinSkew localNow authNow skewBound)

/-- Check whether a signer is dynamically eligible for `payment` under `state`. -/
def signerEligible (policy : QuorumPolicy) (state : TreasuryState)
    (payment : PaymentOperation) (signer : Signer) : Bool :=
  !signer.id.isEmpty &&
  !state.revokedSigners.contains signer.id &&
  (!policy.excludeProposer || signer.id != payment.proposer)

/-- Hardened quorum admission check:
- distinct signer IDs (`Nodup`) preventing duplicate-signer weight inflation,
- every signer non-empty, non-revoked, and not the payment proposer,
- combined signer weight ≥ `policy.threshold`. -/
def quorumSatisfied (policy : QuorumPolicy) (state : TreasuryState)
    (payment : PaymentOperation) (signers : List Signer) : Bool :=
  distinctSignerIdsBool signers &&
  signers.all (signerEligible policy state payment) &&
  decide (totalSignerWeight signers ≥ policy.threshold)

/-- Unified treasury control events. -/
inductive ControlEvent where
  | placeHold (payment : PaymentOperation) (amountMinor : Nat)
  | releaseWire (signers : List Signer)
  | cancelHold
  | settleWire
  | emergencyFreeze
  | revokeSigner (signerId : String)
  | recoverTelemetry (live : LiveTelemetry)
  deriving DecidableEq, Repr

/-- C4 operation precedence list used as Axis 2 of MOP multiple dispatch. -/
def ControlEvent.opPrecedence : ControlEvent → List String
  | .placeHold _ _ => ["place-hold", "mutating-op", "treasury-op"]
  | .releaseWire _ => ["release-wire", "mutating-op", "treasury-op"]
  | .cancelHold => ["cancel-hold", "mutating-op", "treasury-op"]
  | .settleWire => ["settle-wire", "lifecycle-op", "treasury-op"]
  | .emergencyFreeze => ["emergency-freeze", "control-op", "treasury-op"]
  | .revokeSigner _ => ["revoke-signer", "control-op", "treasury-op"]
  | .recoverTelemetry _ => ["recover-telemetry", "control-op", "treasury-op"]

/-! ## 2. Scheme-Style POO Prototype Profiles & Object Contracts -/

inductive ProfileKey where
  | railName
  | railPrecedence
  | threshold
  | skewBound
  | excludeProposer
  | quorumPolicy
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Hashable

abbrev ProfileValue : ProfileKey → Type
  | .railName => String
  | .railPrecedence => List String
  | .threshold => Nat
  | .skewBound => Nat
  | .excludeProposer => Bool
  | .quorumPolicy => QuorumPolicy

abbrev ProfileObject := LeanPoo.Object.Dataflow.Instance ProfileKey ProfileValue

/-- Define a base POO treasury profile object with reactive `derived` policy slot. -/
def defineProfile (name railName : String) (railPrecedence : List String)
    (threshold skewBound : Nat) (excludeProposer : Bool := true) :
    Except (LeanPoo.Object.Dataflow.Error ProfileKey) ProfileObject :=
  LeanPoo.Object.Dataflow.define name do
    LeanPoo.Object.Dataflow.Builder.value .railName railName
    value .railPrecedence railPrecedence
    value .threshold threshold
    value .skewBound skewBound
    value .excludeProposer excludeProposer
    derived .quorumPolicy
      ((fun t e => ({ threshold := t, excludeProposer := e } : QuorumPolicy))
        <$> Expr.need (Value := ProfileValue) .threshold
        <*> Expr.need (Value := ProfileValue) .excludeProposer)

/-- Prototype delegation (`extendWith`): derive a specialized rail profile
inheriting `.skewBound` and `.excludeProposer` while overriding rail C4
precedence and threshold, recomputing `.quorumPolicy` automatically. -/
def extendProfileForRail (parent : ProfileObject) (name railName : String)
    (railPrecedence : List String) (threshold : Nat) :
    Except (LeanPoo.Object.Dataflow.Error ProfileKey) ProfileObject :=
  parent.extendWith name do
    value .railName railName
    value .railPrecedence railPrecedence
    value .threshold threshold

/-- Prototype override (`extendWith`) changing only `excludeProposer` (used to
test ObjectContract rejection of unsafe profile mutations). -/
def extendProfileExcludeProposer (parent : ProfileObject) (name : String)
    (excludeProposer : Bool) :
    Except (LeanPoo.Object.Dataflow.Error ProfileKey) ProfileObject :=
  parent.extendWith name do
    value .excludeProposer excludeProposer

private def profileShape : ObjectContract.Contract ProfileObject ProfileKey Unit String :=
  CedarPooSpec.Functional.ObjectProfile.shape
    [.railName, .railPrecedence, .threshold, .skewBound, .excludeProposer, .quorumPolicy]

/-- Scheme-style Object Contract enforcing production treasury profile invariants:
- non-empty rail identity and C4 precedence list,
- multi-party quorum `threshold ≥ 2` (forbids single-signer rubber-stamps),
- `excludeProposer = true` (enforces maker-checker separation),
- positive physical clock uncertainty envelope `skewBound > 0`,
- exact reactive alignment of derived `.quorumPolicy`. -/
def profileContract : ObjectContract.Contract ProfileObject ProfileKey Unit String :=
  ObjectContract.refine profileShape fun profile path =>
    match profile.read .railName, profile.read .railPrecedence,
          profile.read .threshold, profile.read .skewBound,
          profile.read .excludeProposer, profile.read .quorumPolicy with
    | some rail, some prec, some thresh, some skew, some excl, some pol =>
        (if rail.isEmpty then [.rejected (path ++ [.railName]) "empty rail name"] else []) ++
        (if prec.isEmpty then [.rejected (path ++ [.railPrecedence]) "empty rail precedence"] else []) ++
        (if thresh < 2 then [.rejected (path ++ [.threshold]) "quorum threshold must be >= 2"] else []) ++
        (if skew == 0 then [.rejected (path ++ [.skewBound]) "clock skewBound must be > 0"] else []) ++
        (if !excl then [.rejected (path ++ [.excludeProposer]) "proposer exclusion must be enabled"] else []) ++
        (if pol != { threshold := thresh, excludeProposer := excl } then
           [.rejected (path ++ [.quorumPolicy]) "derived quorumPolicy mismatch"] else [])
    | _, _, _, _, _, _ => [.rejected path "incomplete treasury profile slots"]

def profileIssues (profile : ProfileObject) : List (ObjectContract.Issue ProfileKey String) :=
  ObjectContract.diagnose profileContract profile []

/-- Contract-checked projection of `QuorumPolicy` from a `ProfileObject`. -/
def profilePolicy? (profile : ProfileObject) : Option QuorumPolicy :=
  CedarPooSpec.Functional.ObjectProfile.read profileContract profile .quorumPolicy

/-- Contract-checked projection of rail C4 precedence from a `ProfileObject`. -/
def profileRailPrecedence? (profile : ProfileObject) : Option (List String) :=
  CedarPooSpec.Functional.ObjectProfile.read profileContract profile .railPrecedence

theorem profilePolicy_requires_contract (profile : ProfileObject) (policy : QuorumPolicy)
    (accepted : profilePolicy? profile = some policy) :
    ObjectContract.diagnose profileContract profile [] = [] :=
  CedarPooSpec.Functional.ObjectProfile.read_requires_contract profileContract profile _ _ accepted

/-! ## 3. Hardened Pure Transitions & Kernel Safety Laws -/

def placeHold (state : TreasuryState) (payment : PaymentOperation)
    (amountMinor : Nat) : Option TreasuryState :=
  if !state.frozen && state.phase == .idle && amountMinor > 0 &&
      payment.wellFormed && !state.usedNonces.contains payment.nonce &&
      state.localNow + state.skewBound < payment.expiresAt then
    some { state with
      phase := .held
      heldMinor := amountMinor
      activePayment := some payment
      usedNonces := payment.nonce :: state.usedNonces
      auditCount := state.auditCount + 1 }
  else none

def releaseWire (policy : QuorumPolicy) (state : TreasuryState)
    (signers : List Signer) : Option TreasuryState :=
  match state.activePayment with
  | none => none
  | some payment =>
      if !state.frozen && state.phase == .held &&
          state.localNow + state.skewBound < payment.expiresAt &&
          quorumSatisfied policy state payment signers then
        some { state with
          phase := .wireReleased
          auditCount := state.auditCount + 1 }
      else none

def cancelHold (state : TreasuryState) : Option TreasuryState :=
  if state.phase == .held then
    some { state with
      phase := .cancelled
      heldMinor := 0
      auditCount := state.auditCount + 1 }
  else none

def settleWire (state : TreasuryState) : Option TreasuryState :=
  if state.phase == .wireReleased then
    some { state with
      phase := .settled
      auditCount := state.auditCount + 1 }
  else none

def emergencyFreeze (state : TreasuryState) : TreasuryState :=
  { state with
    frozen := true
    auditCount := state.auditCount + 1 }

def revokeSigner (state : TreasuryState) (signerId : String) : TreasuryState :=
  { state with
    revokedSigners := signerId :: state.revokedSigners
    auditCount := state.auditCount + 1 }

def recoverTelemetry (state : TreasuryState) (live : LiveTelemetry) : Option TreasuryState :=
  if clockWithinSkewBool live.localNow live.authNow state.skewBound &&
      state.authNow ≤ live.authNow then
    some { state with
      localNow := live.localNow
      authNow := live.authNow
      frozen := state.frozen || live.frozenHint
      auditCount := state.auditCount + 1 }
  else none

def step (policy : QuorumPolicy) (state : TreasuryState) : ControlEvent → TreasuryState
  | .placeHold payment amt => (placeHold state payment amt).getD state
  | .releaseWire signers => (releaseWire policy state signers).getD state
  | .cancelHold => (cancelHold state).getD state
  | .settleWire => (settleWire state).getD state
  | .emergencyFreeze => emergencyFreeze state
  | .revokeSigner id => revokeSigner state id
  | .recoverTelemetry live => (recoverTelemetry state live).getD state

def run (policy : QuorumPolicy) (state : TreasuryState) : List ControlEvent → TreasuryState
  | [] => state
  | ev :: rest => run policy (step policy state ev) rest

/-! ## 4. CLOS/Scheme-Style MOP Multiple Dispatch & Method Combination -/

/-- Complete call record passed to the 2-axis MOP multimethod dispatcher. -/
structure DispatchCall where
  railPrecedence : List String
  policy : QuorumPolicy
  state : TreasuryState
  event : ControlEvent
  deriving DecidableEq, Repr

/-- CLOS/Scheme standard method combination (`:around`, `:before`, `:primary`,
`:after`) returning `Option TreasuryState`. -/
abbrev TreasuryMethod := Contribution DispatchCall Option TreasuryState

/-- 2-axis C4 multiple-dispatch generic function:
- Axis 1: Payment rail C4 precedence (e.g. `["fedwire-high-value", "wire", "payment-rail"]`)
- Axis 2: Operation C4 precedence (`ControlEvent.opPrecedence`) -/
abbrev TreasuryMultimethod := Multimethod DispatchCall TreasuryMethod (Option TreasuryState)

/-- Empty MOP generic function using `Multimethod.standard` method combination. -/
def emptyDispatcher : TreasuryMultimethod :=
  Multimethod.standard 2 (fun call => [call.railPrecedence, call.event.opPrecedence]) (fun _ => none)

/-- Hardened `:around` security combinators (non-bypassable outer wrappers
installed on abstract C4 super-specializers so NO rail `:primary` override can
bypass emergency freeze, distinct weighted non-proposer quorum, skew-safe
lease freshness, or post-pivot irreversibility). -/
def hardenedAroundDeclarations : List (Declaration DispatchCall TreasuryMethod) :=
  [ .contribute "around:freeze-and-quorum-release" [.any, .prototype "release-wire"]
      (.around fun next call =>
        match call.event, call.state.activePayment with
        | .releaseWire signers, some payment =>
            if !call.state.frozen && call.state.phase == .held &&
                call.state.localNow + call.state.skewBound < payment.expiresAt &&
                quorumSatisfied call.policy call.state payment signers then
              next ()
            else none
        | _, _ => none)
  , .contribute "around:pre-pivot-cancel-only" [.any, .prototype "cancel-hold"]
      (.around fun next call =>
        if call.state.phase == .held then next () else none)
  , .contribute "around:freeze-blocks-hold" [.any, .prototype "place-hold"]
      (.around fun next call =>
        if !call.state.frozen then next () else none)
  , .contribute "around:monotone-freeze-recover" [.any, .prototype "recover-telemetry"]
      (.around fun next call => do
        let updated ← next ()
        if call.state.frozen && !updated.frozen then none else some updated)
  ]

/-- Base rail-agnostic and rail-specialized `:primary` methods installed via
`DeclarativeMetadata.Declaration`. -/
def hardenedPrimaryDeclarations : List (Declaration DispatchCall TreasuryMethod) :=
  [ .contribute "primary:place-hold" [.prototype "payment-rail", .prototype "place-hold"]
      (.primary fun _ call =>
        match call.event with
        | .placeHold payment amt => placeHold call.state payment amt
        | _ => none)
  , .contribute "primary:wire-release" [.prototype "wire", .prototype "release-wire"]
      (.primary fun _ call =>
        match call.event with
        | .releaseWire signers => releaseWire call.policy call.state signers
        | _ => none)
  , .contribute "primary:fedwire-high-value-release" [.prototype "fedwire-high-value", .prototype "release-wire"]
      (.primary fun next call =>
        -- Specialized high-value Fedwire rail delegates through `call-next-method`
        -- after confirming Fedwire rail identity on the active payment.
        match call.state.activePayment with
        | some payment =>
            if payment.network == "fedwire" then next () else none
        | none => none)
  , .contribute "primary:cancel-hold" [.prototype "payment-rail", .prototype "cancel-hold"]
      (.primary fun _ call => cancelHold call.state)
  , .contribute "primary:settle-wire" [.prototype "payment-rail", .prototype "settle-wire"]
      (.primary fun _ call => settleWire call.state)
  , .contribute "primary:emergency-freeze" [.prototype "payment-rail", .prototype "emergency-freeze"]
      (.primary fun _ call => some (emergencyFreeze call.state))
  , .contribute "primary:revoke-signer" [.prototype "payment-rail", .prototype "revoke-signer"]
      (.primary fun _ call =>
        match call.event with
        | .revokeSigner id => some (revokeSigner call.state id)
        | _ => none)
  , .contribute "primary:recover-telemetry" [.prototype "payment-rail", .prototype "recover-telemetry"]
      (.primary fun _ call =>
        match call.event with
        | .recoverTelemetry live => recoverTelemetry call.state live
        | _ => none)
  ]

/-- Assemble the hardened MOP dispatcher via `DeclarativeMetadata.install`. -/
def hardenedDispatcher? : Except MultimethodError TreasuryMultimethod :=
  DeclarativeMetadata.install emptyDispatcher
    (hardenedAroundDeclarations ++ hardenedPrimaryDeclarations)

/-! ## 5. Scheme-Style Dependent Execution Contract (`DeclarativeMetadata.Contract`) -/

/-- Decidable relational contract atoms checked across every MOP dispatch call. -/
inductive TreasuryAtom where
  | freezePreserved
  | frozenBlocksRelease
  | postPivotIrreversible
  | noncesMonotone
  | releaseWithinAuthClock
  | releaseDistinctNonProposerQuorum
  deriving DecidableEq, Repr

/-- Conjunction of all six production treasury safety atoms. -/
def treasuryRule : Formula TreasuryAtom :=
  .both (.atom .freezePreserved)
    (.both (.atom .frozenBlocksRelease)
      (.both (.atom .postPivotIrreversible)
        (.both (.atom .noncesMonotone)
          (.both (.atom .releaseWithinAuthClock)
            (.atom .releaseDistinctNonProposerQuorum)))))

/-- Relational meaning of each `TreasuryAtom` on `(call, result)`. -/
def treasuryAtomMeaning (atom : TreasuryAtom) (call : DispatchCall)
    (result : Option TreasuryState) : Prop :=
  match result with
  | none => True
  | some next =>
      match atom with
      | .freezePreserved =>
          call.state.frozen = true → next.frozen = true
      | .frozenBlocksRelease =>
          call.state.frozen = true → next.phase ≠ .wireReleased
      | .postPivotIrreversible =>
          call.state.phase.isPostPivot = true → next.phase.isPostPivot = true
      | .noncesMonotone =>
          ∀ n ∈ call.state.usedNonces, n ∈ next.usedNonces
      | .releaseWithinAuthClock =>
          match call.event, call.state.activePayment with
          | .releaseWire _, some payment => call.state.authNow < payment.expiresAt
          | _, _ => True
      | .releaseDistinctNonProposerQuorum =>
          match call.event, call.state.activePayment with
          | .releaseWire signers, some payment =>
              distinctSignerIds signers ∧
              (∀ s ∈ signers, signerEligible call.policy call.state payment s = true) ∧
              totalSignerWeight signers ≥ call.policy.threshold
          | _, _ => True

instance treasuryAtomDecidable (atom : TreasuryAtom) (call : DispatchCall)
    (result : Option TreasuryState) : Decidable (treasuryAtomMeaning atom call result) := by
  cases result with
  | none => exact isTrue trivial
  | some next =>
      cases atom <;> unfold treasuryAtomMeaning
      · infer_instance
      · infer_instance
      · infer_instance
      · infer_instance
      · cases call.event <;> cases call.state.activePayment <;> infer_instance
      · cases call.event <;> cases call.state.activePayment <;>
          (unfold distinctSignerIds; infer_instance)

/-- Scheme-style dependent execution contract wrapping any `TreasuryMultimethod.call`:
- Precondition (`input`): physical clock skew within `call.state.skewBound`.
- Relational postcondition (`rule`): all 6 `TreasuryAtom` invariants hold.
Any buggy MOP dispatcher that violates even ONE atom is rejected with
`Failure.logic`; any valid execution returns a proof-carrying `Invocation`. -/
def treasuryContract : DeclarativeMetadata.Contract TreasuryAtom DispatchCall (Option TreasuryState) where
  input :=
    { name := "physical-clock-within-skew"
      holds := fun call => clockWithinSkew call.state.localNow call.state.authNow call.state.skewBound
      decide := fun _ => inferInstance }
  output :=
    { name := "optional-treasury-state"
      holds := fun _ => True
      decide := fun _ => inferInstance }
  meaning := treasuryAtomMeaning
  decide := treasuryAtomDecidable
  rule := treasuryRule

/-- Invoke a MOP `TreasuryMultimethod` strictly through `treasuryContract`. -/
def invokeChecked (dispatcher : TreasuryMultimethod) (call : DispatchCall) :
    Except (Failure MultimethodError)
      (Invocation treasuryContract dispatcher.call call) :=
  treasuryContract.invoke dispatcher.call call

/-- Every certified `Invocation` receipt from `invokeChecked` carries all 6
contract guarantees directly as Lean propositions. -/
theorem invokeChecked_guarantees (dispatcher : TreasuryMultimethod) (call : DispatchCall)
    (receipt : Invocation treasuryContract dispatcher.call call) :
    treasuryAtomMeaning .freezePreserved call receipt.result ∧
    treasuryAtomMeaning .frozenBlocksRelease call receipt.result ∧
    treasuryAtomMeaning .postPivotIrreversible call receipt.result ∧
    treasuryAtomMeaning .noncesMonotone call receipt.result ∧
    treasuryAtomMeaning .releaseWithinAuthClock call receipt.result ∧
    treasuryAtomMeaning .releaseDistinctNonProposerQuorum call receipt.result := by
  have h := receipt.logic
  simp only [treasuryContract, treasuryRule, Formula.Holds] at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-! ## 6. Constructive Kernel Safety Theorems (`0 sorryAx`, `0 native_decide`, `0 Classical.choice`) -/

/-- **Defense 1 (Anti-Duplicate-Signer Inflation)**: a single signer with
`weight < threshold` can NEVER reach quorum even when repeated arbitrarily. -/
theorem duplicate_signer_cannot_reach_quorum
    (policy : QuorumPolicy) (state : TreasuryState) (signers : List Signer)
    (target : Signer)
    (hOnly : ∀ x ∈ signers, x.id = target.id ∧ x.weight = target.weight)
    (hBelow : target.weight < policy.threshold) :
    releaseWire policy state signers = none := by
  unfold releaseWire
  cases hPay : state.activePayment with
  | none => rfl
  | some payment =>
      simp only []
      split
      · rename_i hCond
        exfalso
        simp only [Bool.and_eq_true, quorumSatisfied, distinctSignerIdsBool,
          decide_eq_true_eq] at hCond
        have hNodup : (signers.map Signer.id).Nodup := hCond.2.1.1
        have hGe : totalSignerWeight signers ≥ policy.threshold := hCond.2.2
        cases signers with
        | nil =>
            simp [totalSignerWeight] at hGe
            omega
        | cons a rest =>
            have hA := hOnly a List.mem_cons_self
            cases rest with
            | nil =>
                simp [totalSignerWeight, hA.2] at hGe
                omega
            | cons b bs =>
                have hB := hOnly b (List.mem_cons_of_mem a List.mem_cons_self)
                have hNotMem := (List.nodup_cons.mp hNodup).1
                apply hNotMem
                rw [hA.1, ← hB.1]
                exact List.mem_cons_self
      · rfl

/-- **Defense 2 (Proposer Exclusion)**: when `policy.excludeProposer = true`,
any approval bundle containing the payment's proposer is provably rejected. -/
theorem proposer_cannot_contribute_quorum
    (policy : QuorumPolicy) (state : TreasuryState) (payment : PaymentOperation)
    (signers : List Signer) (s : Signer)
    (hExcl : policy.excludeProposer = true)
    (hAct : state.activePayment = some payment)
    (hMem : s ∈ signers) (hSelf : s.id = payment.proposer) :
    releaseWire policy state signers = none := by
  unfold releaseWire
  rw [hAct]
  simp only []
  split
  · rename_i hCond
    exfalso
    simp only [Bool.and_eq_true, quorumSatisfied, List.all_eq_true,
      signerEligible, hExcl, Bool.not_true, Bool.false_or, bne_iff_ne] at hCond
    have hElig := hCond.2.1.2 s hMem
    exact hElig.2 hSelf
  · rfl

/-- **Defense 3 (Revoked Signer Rejection)**: any approval bundle containing a
revoked signer is provably rejected. -/
theorem revoked_signer_cannot_release
    (policy : QuorumPolicy) (state : TreasuryState) (signers : List Signer) (s : Signer)
    (hMem : s ∈ signers) (hRev : state.revokedSigners.contains s.id = true) :
    releaseWire policy state signers = none := by
  unfold releaseWire
  cases hPay : state.activePayment with
  | none => rfl
  | some payment =>
      simp only []
      split
      · rename_i hCond
        exfalso
        simp only [Bool.and_eq_true, quorumSatisfied, List.all_eq_true,
          signerEligible, Bool.not_eq_true'] at hCond
        have hElig := hCond.2.1.2 s hMem
        rw [hRev] at hElig
        cases hElig.1.2
      · rfl

/-- **Defense 4 (Zero-Staleness Under Bounded Clock Skew)**: whenever the clock
satisfies `clockWithinSkew` and `releaseWire` succeeds, authoritative time
`state.authNow` is strictly before `payment.expiresAt`. -/
theorem zero_stale_release_under_skew
    (policy : QuorumPolicy) (state next : TreasuryState) (payment : PaymentOperation)
    (signers : List Signer)
    (hSkew : clockWithinSkew state.localNow state.authNow state.skewBound)
    (hAct : state.activePayment = some payment)
    (hRel : releaseWire policy state signers = some next) :
    state.authNow < payment.expiresAt := by
  unfold releaseWire at hRel
  rw [hAct] at hRel
  simp only [] at hRel
  split at hRel
  · rename_i hCond
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
    have hLocal : state.localNow + state.skewBound < payment.expiresAt := hCond.1.2
    have hAuthLe : state.authNow ≤ state.localNow + state.skewBound := hSkew.2
    omega
  · cases hRel

/-- **Defense 5a (Fail-Closed Emergency Freeze Persistence — Single Step)**. -/
theorem step_preserves_frozen (policy : QuorumPolicy) (state : TreasuryState)
    (hFrozen : state.frozen = true) (ev : ControlEvent) :
    (step policy state ev).frozen = true := by
  cases ev with
  | placeHold payment amt =>
      simp [step, placeHold, hFrozen]
  | releaseWire signers =>
      simp only [step, releaseWire]
      cases state.activePayment <;> simp [hFrozen]
  | cancelHold =>
      simp only [step, cancelHold]
      split <;> simp [hFrozen]
  | settleWire =>
      simp only [step, settleWire]
      split <;> simp [hFrozen]
  | emergencyFreeze => rfl
  | revokeSigner id => exact hFrozen
  | recoverTelemetry live =>
      simp only [step, recoverTelemetry]
      split <;> simp [hFrozen]

/-- **Defense 5b (Fail-Closed Emergency Freeze Persistence — Arbitrary Trace)**. -/
theorem run_preserves_frozen (policy : QuorumPolicy) (state : TreasuryState)
    (hFrozen : state.frozen = true) (evs : List ControlEvent) :
    (run policy state evs).frozen = true := by
  induction evs generalizing state with
  | nil => exact hFrozen
  | cons ev rest ih =>
      exact ih (step policy state ev) (step_preserves_frozen policy state hFrozen ev)

/-- A frozen treasury state can never release a wire. -/
theorem frozen_blocks_release (policy : QuorumPolicy) (state : TreasuryState)
    (hFrozen : state.frozen = true) (signers : List Signer) :
    releaseWire policy state signers = none := by
  unfold releaseWire
  cases state.activePayment <;> simp [hFrozen]

/-- **Defense 5c (Post-Freeze Wire Release Impossibility Across Traces)**. -/
theorem run_frozen_blocks_release (policy : QuorumPolicy) (state : TreasuryState)
    (hFrozen : state.frozen = true) (evs : List ControlEvent) (signers : List Signer) :
    releaseWire policy (run policy state evs) signers = none :=
  frozen_blocks_release policy (run policy state evs)
    (run_preserves_frozen policy state hFrozen evs) signers

/-- **Defense 6a (Irreversible Wire Pivot — Single Step)**. -/
theorem step_preserves_postPivot (policy : QuorumPolicy) (state : TreasuryState)
    (hPost : state.phase.isPostPivot = true) (ev : ControlEvent) :
    (step policy state ev).phase.isPostPivot = true := by
  cases ev with
  | placeHold payment amt =>
      have hNotIdle : (state.phase == .idle) = false := by
        cases hP : state.phase <;> simp_all [SettlementPhase.isPostPivot]
      simp [step, placeHold, hNotIdle, hPost]
  | releaseWire signers =>
      have hNotHeld : (state.phase == .held) = false := by
        cases hP : state.phase <;> simp_all [SettlementPhase.isPostPivot]
      simp only [step, releaseWire]
      cases state.activePayment <;> simp [hNotHeld, hPost]
  | cancelHold =>
      have hNotHeld : (state.phase == .held) = false := by
        cases hP : state.phase <;> simp_all [SettlementPhase.isPostPivot]
      simp [step, cancelHold, hNotHeld, hPost]
  | settleWire =>
      simp only [step, settleWire]
      split
      · rfl
      · exact hPost
  | emergencyFreeze => exact hPost
  | revokeSigner id => exact hPost
  | recoverTelemetry live =>
      simp only [step, recoverTelemetry]
      split <;> exact hPost

/-- **Defense 6b (Irreversible Wire Pivot — Arbitrary Trace)**. -/
theorem run_preserves_postPivot (policy : QuorumPolicy) (state : TreasuryState)
    (hPost : state.phase.isPostPivot = true) (evs : List ControlEvent) :
    (run policy state evs).phase.isPostPivot = true := by
  induction evs generalizing state with
  | nil => exact hPost
  | cons ev rest ih =>
      exact ih (step policy state ev) (step_preserves_postPivot policy state hPost ev)

/-- **Defense 7a (Monotone Consumed Nonces — Single Step)**. -/
theorem step_retains_usedNonce (policy : QuorumPolicy) (state : TreasuryState)
    (nonce : String) (hUsed : nonce ∈ state.usedNonces) (ev : ControlEvent) :
    nonce ∈ (step policy state ev).usedNonces := by
  cases ev with
  | placeHold payment amt =>
      simp only [step, placeHold]
      split
      · exact List.mem_cons_of_mem payment.nonce hUsed
      · exact hUsed
  | releaseWire signers =>
      simp only [step, releaseWire]
      cases state.activePayment with
      | none => exact hUsed
      | some _ =>
          simp only []
          split <;> exact hUsed
  | cancelHold =>
      simp only [step, cancelHold]
      split <;> exact hUsed
  | settleWire =>
      simp only [step, settleWire]
      split <;> exact hUsed
  | emergencyFreeze => exact hUsed
  | revokeSigner id => exact hUsed
  | recoverTelemetry live =>
      simp only [step, recoverTelemetry]
      split <;> exact hUsed

/-- **Defense 7b (Monotone Consumed Nonces — Arbitrary Trace)**. -/
theorem run_retains_usedNonce (policy : QuorumPolicy) (state : TreasuryState)
    (nonce : String) (hUsed : nonce ∈ state.usedNonces) (evs : List ControlEvent) :
    nonce ∈ (run policy state evs).usedNonces := by
  induction evs generalizing state with
  | nil => exact hUsed
  | cons ev rest ih =>
      exact ih (step policy state ev) (step_retains_usedNonce policy state nonce hUsed ev)

end CedarPooSpec.Vertical.FinancialServices.TreasuryGovernance
