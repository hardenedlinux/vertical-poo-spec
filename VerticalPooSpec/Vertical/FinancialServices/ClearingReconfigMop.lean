import LeanPoo.Object.MOP
import LeanPoo.Functional.DeclarativeMetadata
import LeanPoo.Business.Reconfiguration
import LeanPoo.Business.Projection
import LeanPoo.Business.Syntax
import LeanPoo.Quint.Spec
import LeanPoo.Quint.Emit
import LeanPoo.Quint.Orchestrator

/-!
Multi-Currency Cross-Border Clearing & Live Signer-Epoch Reconfiguration
(`ClearingReconfigMop`).

Combines the latest `LeanPoo` pillars cleanly while preserving strict
orthogonality between MOP dispatch and behavioral contracts:

1. **Monad-Free Functional CLOS Multiple Dispatch (`LeanPoo.Object.MOP.Generic`)**:
   Composes `(CorridorProfile × ClearingEvent)` dispatch rules via `Generic.binary`,
   `Generic.extend`, `MOP.primary2`, `MOP.around2`, and `MOP.refine2` with zero
   `Monad`, zero `Id`, and zero embedded contracts.
2. **Strictly Orthogonal Contracts (`LeanPoo.Functional.DeclarativeMetadata.Contract`)**:
   Wraps `MOP.Generic.asExecutor` from outside to enforce input preconditions,
   output admissibility, multi-asset conservation, protocol-favorable rounding,
   joint-consensus quorum handover, and four-valued fail-closed policy composition.
3. **Track IX Reconfiguration & Accounting Laws (`LeanPoo.Business.Reconfiguration`)**:
   Constructive kernel proofs for `JointQuorumLaw` (cross-epoch intersection),
   `MultiAssetConservationLaw`, `RoundingDirectionLaw`, and `PolicyLatticeLaw`.
4. **Constructive Backward Refutation & Single-Source Quint/TLC Projection**:
   Refutes split-brain handover defects inside Lean's kernel via
   `refuteBusinessThreats` and projects runnable `.qnt` models + Scheme host
   callsite guards from the same state model.
-/

namespace VerticalPooSpec.Vertical.FinancialServices.ClearingReconfigMop

open LeanPoo.Object
open LeanPoo.Functional.DeclarativeMetadata
open LeanPoo.Proof
open LeanPoo.Business
open LeanPoo.Business.Syntax
open LeanPoo.Quint
open LeanPoo.Quint.Orchestrator
open LeanPoo.Verification

/-! ## 1. Multi-Currency Domain & C4 Dispatch Hierarchies -/

inductive Currency where
  | usd
  | eur
  | jpy
  deriving DecidableEq, Repr, BEq

inductive CorridorKind where
  | clearingCorridor
  | regional
  | crossBorder
  | swiftGpi
  | sepaInstant
  | sanctioned
  deriving DecidableEq, Repr, BEq

structure CorridorProfile where
  name : String
  kind : CorridorKind
  feeBps : Nat
  maxSettlementUnits : Nat
  deriving DecidableEq, Repr

instance : C4Dispatch CorridorProfile where
  precedence c :=
    match c.kind with
    | .clearingCorridor => ["ClearingCorridor"]
    | .regional => ["Regional", "ClearingCorridor"]
    | .crossBorder => ["CrossBorder", "ClearingCorridor"]
    | .swiftGpi => ["SwiftGpi", "CrossBorder", "ClearingCorridor"]
    | .sepaInstant => ["SepaInstant", "Regional", "ClearingCorridor"]
    | .sanctioned => ["Sanctioned", "Restricted", "CrossBorder", "ClearingCorridor"]

inductive ClearingEventKind where
  | rotateEpoch
  | fxConvert
  | settle
  deriving DecidableEq, Repr, BEq

/-- Clearing operation request carrying signer attestations, target epoch,
currency conversion parameters, and multi-party policy votes. -/
structure ClearingEvent where
  kind : ClearingEventKind
  epoch : Nat
  sourceAsset : Currency
  targetAsset : Currency
  grossAmount : Nat
  rateNumerator : Nat
  rateDenominator : Nat
  approvers : List String
  policyVotes : List PolicyDecision
  deriving DecidableEq, Repr

instance : C4Dispatch ClearingEvent where
  precedence e :=
    match e.kind with
    | .rotateEpoch => ["RotateEpoch", "GovernanceOp", "ClearingEvent"]
    | .fxConvert => ["FxConvert", "SettlementOp", "ClearingEvent"]
    | .settle => ["Settle", "SettlementOp", "ClearingEvent"]

/-- Multi-currency clearing ledger with live signer-epoch handover tracking
and protocol-favorable rounding surplus accumulator. -/
structure ClearingState where
  epoch : Nat
  inHandover : Bool
  usdPool : Int
  eurPool : Int
  jpyPool : Int
  usdExternal : Int
  eurExternal : Int
  jpyExternal : Int
  roundingSurplus : Int
  settledCount : Nat
  deriving DecidableEq, Repr

def ClearingState.poolOf (s : ClearingState) : Currency → Int
  | .usd => s.usdPool
  | .eur => s.eurPool
  | .jpy => s.jpyPool

def ClearingState.externalOf (s : ClearingState) : Currency → Int
  | .usd => s.usdExternal
  | .eur => s.eurExternal
  | .jpy => s.jpyExternal

def ClearingState.totalAsset (s : ClearingState) (c : Currency) : Int :=
  s.poolOf c + s.externalOf c

def ClearingState.creditPool (s : ClearingState) (c : Currency) (delta : Int) : ClearingState :=
  match c with
  | .usd => { s with usdPool := s.usdPool + delta }
  | .eur => { s with eurPool := s.eurPool + delta }
  | .jpy => { s with jpyPool := s.jpyPool + delta }

def ClearingState.creditExternal (s : ClearingState) (c : Currency) (delta : Int) : ClearingState :=
  match c with
  | .usd => { s with usdExternal := s.usdExternal + delta }
  | .eur => { s with eurExternal := s.eurExternal + delta }
  | .jpy => { s with jpyExternal := s.jpyExternal + delta }

/-! ## 2. Signer Epoch Weights, Policy Lattice & Directional Rounding -/

/-- Old-epoch weighted signer table (`total = 5`, majority threshold = `3`). -/
def oldEpochWeight : String → Nat
  | "signer-alpha" => 2
  | "signer-beta" => 2
  | "signer-gamma" => 1
  | _ => 0

/-- New-epoch weighted signer table (`total = 5`, majority threshold = `3`). -/
def newEpochWeight : String → Nat
  | "signer-beta" => 2
  | "signer-delta" => 2
  | "signer-epsilon" => 1
  | _ => 0

def oldEpochThreshold : Nat := 3
def newEpochThreshold : Nat := 3

def eligibleSigner (s : String) : Bool :=
  oldEpochWeight s > 0 || newEpochWeight s > 0

def jointQuorumSatisfied (approvers : List String) : Bool :=
  decide approvers.Nodup &&
  approvers.all eligibleSigner &&
  decide (totalWeight oldEpochWeight approvers ≥ oldEpochThreshold) &&
  decide (totalWeight newEpochWeight approvers ≥ newEpochThreshold)

/-- Four-valued fail-closed aggregation of independent policy votes
(`PolicyDecision.denyOverrides` from `LeanPoo.Business.Reconfiguration`). -/
def aggregateVotes (votes : List PolicyDecision) : PolicyDecision :=
  votes.foldl denyOverrides .abstain

def votesFailClosedPermit (votes : List PolicyDecision) : Bool :=
  match aggregateVotes votes with
  | .permit => true
  | _ => false

/-- Protocol-favorable floor division for FX payout: any fractional remainder
stays in the clearing house (`roundingSurplus ≥ 0`). -/
def floorFxPayout (gross num den : Nat) : Nat :=
  if den = 0 then 0 else (gross * num) / den

/-- Attacker-favorable ceiling division (buggy): overpays fractional dust. -/
def ceilFxPayout (gross num den : Nat) : Nat :=
  if den = 0 then 0 else (gross * num + den - 1) / den

/-- Non-negative rounding surplus retained by protocol-favorable floor payout
(measured in denominator-scaled units: `gross * num - floor * den ≥ 0`). -/
def floorRemainder (gross num den : Nat) : Nat :=
  if den = 0 then 0 else (gross * num) % den

/-! ## 3. Monad-Free Functional CLOS Dispatch (`MOP.Generic`) -/

inductive ClearingStatus where
  | accepted
  | denied (reason : String)
  deriving DecidableEq, Repr, BEq

structure ClearingOutcome where
  status : ClearingStatus
  nextState : ClearingState
  payoutUnits : Nat
  feeUnits : Nat
  deriving DecidableEq, Repr

/-- Input carrier for binary C4 multiple dispatch: `(CorridorProfile × ClearingEvent)`
paired with current `ClearingState` via a C4 wrapper on the first axis. -/
structure ClearingContext where
  state : ClearingState
  corridor : CorridorProfile
  deriving DecidableEq, Repr

instance : C4Dispatch ClearingContext where
  precedence ctx := C4Dispatch.precedence ctx.corridor

abbrev DispatchArgs := ClearingContext × ClearingEvent

def denyOutcome (s : ClearingState) (reason : String) : ClearingOutcome :=
  { status := .denied reason, nextState := s, payoutUnits := 0, feeUnits := 0 }

/-- Hardened functional `MOP.Generic` clearing dispatcher:
- Zero `Monad`, zero `Id`, zero `StateT`, zero embedded contracts!
- `:around` on `Sanctioned × ClearingEvent` unconditionally vetoes sanctioned corridors.
- `:around` on `ClearingCorridor × ClearingEvent` enforces epoch alignment,
  four-valued fail-closed policy votes, and live-handover joint quorum.
- `:primary` rules specialize `RotateEpoch`, `FxConvert`, and `Settle`.
- `:refine` on `SwiftGpi × SettlementOp` records SWIFT GPI correspondent fee metadata
  without altering asset conservation. -/
def hardenedClearingDispatcher : MOP.Generic DispatchArgs ClearingOutcome :=
  (MOP.Generic.binary (onMissing := fun (ctx, _) => denyOutcome ctx.state "unhandled-corridor")).extend
    [ -- Non-bypassable sanctioned corridor veto (`:around`)
      MOP.around2 "Sanctioned" "ClearingEvent" (fun _ (ctx, _) =>
        denyOutcome ctx.state "sanctioned-corridor"),
      -- Global governance gate (`:around`): epoch freshness, four-valued policy,
      -- and joint-consensus dual quorum whenever `inHandover = true`.
      MOP.around2 "ClearingCorridor" "ClearingEvent" (fun next pair =>
        let (ctx, ev) := pair
        if ev.epoch ≠ ctx.state.epoch then
          denyOutcome ctx.state "stale-epoch"
        else if !votesFailClosedPermit ev.policyVotes then
          denyOutcome ctx.state "policy-lattice-denied"
        else if ctx.state.inHandover && !jointQuorumSatisfied ev.approvers then
          denyOutcome ctx.state "joint-quorum-required"
        else
          next ()),
      -- Primary: live signer-epoch rotation (completes handover & advances epoch)
      MOP.primary2 "ClearingCorridor" "RotateEpoch" (fun _ (ctx, _) =>
        { status := .accepted
          nextState := { ctx.state with
            epoch := ctx.state.epoch + 1
            inHandover := false }
          payoutUnits := 0
          feeUnits := 0 }),
      -- Primary: same-currency settlement (exact conservation: pool → external)
      MOP.primary2 "ClearingCorridor" "Settle" (fun _ (ctx, ev) =>
        let s := ctx.state
        if ev.sourceAsset ≠ ev.targetAsset then
          denyOutcome s "cross-currency-requires-fx"
        else if ev.grossAmount = 0 || ev.grossAmount > ctx.corridor.maxSettlementUnits then
          denyOutcome s "amount-out-of-bounds"
        else if s.poolOf ev.sourceAsset < (ev.grossAmount : Int) then
          denyOutcome s "insufficient-liquidity"
        else
          let s1 := (s.creditPool ev.sourceAsset (-(ev.grossAmount : Int))).creditExternal
            ev.sourceAsset (ev.grossAmount : Int)
          { status := .accepted
            nextState := { s1 with settledCount := s1.settledCount + 1 }
            payoutUnits := ev.grossAmount
            feeUnits := 0 }),
      -- Primary: multi-currency FX conversion with protocol-favorable floor rounding
      MOP.primary2 "CrossBorder" "FxConvert" (fun _ (ctx, ev) =>
        let s := ctx.state
        if ev.rateDenominator = 0 || ev.grossAmount = 0 || ev.grossAmount > ctx.corridor.maxSettlementUnits then
          denyOutcome s "invalid-fx-parameters"
        else if s.poolOf ev.sourceAsset < (ev.grossAmount : Int) then
          denyOutcome s "insufficient-source-liquidity"
        else
          let payout := floorFxPayout ev.grossAmount ev.rateNumerator ev.rateDenominator
          let rem := floorRemainder ev.grossAmount ev.rateNumerator ev.rateDenominator
          if s.poolOf ev.targetAsset < (payout : Int) then
            denyOutcome s "insufficient-target-liquidity"
          else
            -- Both currencies strictly conserved: debit pool & credit external on each leg
            let s1 := (s.creditPool ev.sourceAsset (-(ev.grossAmount : Int))).creditExternal
              ev.sourceAsset (ev.grossAmount : Int)
            let s2 := (s1.creditPool ev.targetAsset (-(payout : Int))).creditExternal
              ev.targetAsset (payout : Int)
            { status := .accepted
              nextState := { s2 with
                roundingSurplus := s2.roundingSurplus + (rem : Int)
                settledCount := s2.settledCount + 1 }
              payoutUnits := payout
              feeUnits := 0 }),
      -- Functional `:refine` on SWIFT GPI settlements: records fee metadata cleanly
      MOP.refine2 "SwiftGpi" "SettlementOp" (fun (ctx, ev) out =>
        match out.status with
        | .accepted => { out with feeUnits := (ev.grossAmount * ctx.corridor.feeBps) / 10000 }
        | .denied _ => out) ]

/-! ## 4. Strictly Orthogonal Behavioral Contract (`DeclarativeMetadata.Contract`) -/

inductive ClearingAtom where
  | conservationPreserved
  | roundingNonDecreasing
  | jointQuorumEnforced
  | policyFailClosed
  | epochFreshness
  deriving DecidableEq, Repr

/-- Dependent safety invariant checked orthogonally against ANY clearing
dispatcher (hardened or buggy) without embedding contracts inside MOP. -/
def clearingAtomHolds (atom : ClearingAtom) (args : DispatchArgs) (out : ClearingOutcome) : Prop :=
  let s0 := args.1.state
  let s1 := out.nextState
  let ev := args.2
  match atom with
  | .conservationPreserved =>
      s1.totalAsset .usd = s0.totalAsset .usd ∧
      s1.totalAsset .eur = s0.totalAsset .eur ∧
      s1.totalAsset .jpy = s0.totalAsset .jpy
  | .roundingNonDecreasing =>
      out.status = .accepted →
      s1.roundingSurplus ≥ s0.roundingSurplus ∧
      (ev.kind = .fxConvert → out.payoutUnits ≤ floorFxPayout ev.grossAmount ev.rateNumerator ev.rateDenominator)
  | .jointQuorumEnforced =>
      out.status = .accepted → s0.inHandover = true → jointQuorumSatisfied ev.approvers = true
  | .policyFailClosed =>
      out.status = .accepted → votesFailClosedPermit ev.policyVotes = true
  | .epochFreshness =>
      out.status = .accepted → ev.epoch = s0.epoch

instance (atom : ClearingAtom) (args : DispatchArgs) (out : ClearingOutcome) :
    Decidable (clearingAtomHolds atom args out) := by
  unfold clearingAtomHolds
  cases atom <;> infer_instance

/-- Strictly orthogonal `DeclarativeMetadata.Contract` wrapping any
`DispatchArgs → Except Error (ClearingOutcome × State)` executor from outside. -/
def clearingContract : Contract ClearingAtom DispatchArgs ClearingOutcome where
  input :=
    { name := "non-negative-pools"
      holds := fun (ctx, _) =>
        ctx.state.usdPool ≥ 0 ∧ ctx.state.eurPool ≥ 0 ∧ ctx.state.jpyPool ≥ 0
      decide := fun _ => inferInstance }
  output :=
    { name := "non-negative-post-pools"
      holds := fun out =>
        out.nextState.usdPool ≥ 0 ∧ out.nextState.eurPool ≥ 0 ∧ out.nextState.jpyPool ≥ 0
      decide := fun _ => inferInstance }
  meaning := clearingAtomHolds
  decide := fun _ _ _ => inferInstance
  rule :=
    .both (.atom .conservationPreserved)
      (.both (.atom .roundingNonDecreasing)
        (.both (.atom .jointQuorumEnforced)
          (.both (.atom .policyFailClosed) (.atom .epochFreshness))))

/-! ## 5. Track IX `BusinessSpec` with Constructive Reconfiguration & Accounting Laws -/

def clearingBaseInv (s : ClearingState) : Prop :=
  s.usdPool ≥ 0 ∧ s.eurPool ≥ 0 ∧ s.jpyPool ≥ 0 ∧ s.roundingSurplus ≥ 0

instance (s : ClearingState) : Decidable (clearingBaseInv s) := by
  unfold clearingBaseInv; infer_instance

def clearingStep (corridor : CorridorProfile) (s : ClearingState) (ev : ClearingEvent) : ClearingState :=
  (hardenedClearingDispatcher.eval ({ state := s, corridor := corridor }, ev)).nextState

def clearingBaseAuth (corridor : CorridorProfile) (s : ClearingState) (ev : ClearingEvent) : Prop :=
  (hardenedClearingDispatcher.eval ({ state := s, corridor := corridor }, ev)).status = .accepted

instance (corridor : CorridorProfile) (s : ClearingState) (ev : ClearingEvent) :
    Decidable (clearingBaseAuth corridor s ev) := by
  unfold clearingBaseAuth; infer_instance

def clearingConserved (s s' : ClearingState) : Prop :=
  ∀ c : Currency, s'.totalAsset c = s.totalAsset c

instance (s s' : ClearingState) : Decidable (clearingConserved s s') :=
  decidable_of_iff
    (s'.totalAsset .usd = s.totalAsset .usd ∧
     s'.totalAsset .eur = s.totalAsset .eur ∧
     s'.totalAsset .jpy = s.totalAsset .jpy)
    ⟨fun ⟨hu, he, hj⟩ c => by cases c <;> assumption,
     fun h => ⟨h .usd, h .eur, h .jpy⟩⟩

/-- Core clearing protocol before layering Track IX sealed guards. -/
def clearingRawSpec (corridor : CorridorProfile) :
    BusinessSpec ClearingState ClearingEvent where
  name := "MultiCurrencyClearingRaw"
  protocol :=
    { inv := clearingBaseInv
      authorized := fun s ev =>
        clearingBaseAuth corridor s ev ∧
        clearingBaseInv (clearingStep corridor s ev) ∧
        clearingConserved s (clearingStep corridor s ev) ∧
        (clearingStep corridor s ev).roundingSurplus ≥ s.roundingSurplus
      transition := fun s ev s' => s' = clearingStep corridor s ev
      step_sound := fun _ _ _ _ hAuth hTrans => by subst hTrans; exact hAuth.2.1 }

/-- Track IX `jointQuorumGuard` enforcing simultaneous old-epoch & new-epoch
weighted quorums whenever `s.inHandover = true`. -/
def clearingJointQuorumGuard : SealedGuard ClearingState ClearingEvent :=
  jointQuorumGuard "clearing-joint-quorum"
    oldEpochWeight newEpochWeight
    oldEpochThreshold newEpochThreshold
    (fun s _ => s.inHandover = true)
    (fun _ ev => ev.approvers)
    (fun _ p => eligibleSigner p = true)

/-- Track IX `policyLatticeGuard` enforcing fail-closed four-valued policy
aggregation (`denyOverrides`). -/
def clearingPolicyLatticeGuard : SealedGuard ClearingState ClearingEvent :=
  policyLatticeGuard "clearing-policy-lattice"
    (fun _ ev => aggregateVotes ev.policyVotes)

/-- Hardened production `BusinessSpec` layering both Track IX sealed guards
onto `clearingRawSpec`. -/
def clearingBusinessSpec (corridor : CorridorProfile) :
    BusinessSpec ClearingState ClearingEvent :=
  let raw := clearingRawSpec corridor
  let withQuorum := withSealedGuard clearingJointQuorumGuard raw raw
  withSealedGuard clearingPolicyLatticeGuard withQuorum withQuorum

/-- Kernel-proved Track IX `JointQuorumLaw` for `clearingBusinessSpec`. -/
theorem clearingBusinessSpec_jointQuorum (corridor : CorridorProfile) :
    JointQuorumLaw (clearingBusinessSpec corridor)
      oldEpochWeight newEpochWeight oldEpochThreshold newEpochThreshold
      (fun s _ => s.inHandover = true)
      (fun _ ev => ev.approvers)
      (fun _ p => eligibleSigner p = true) where
  distinct_approvers := fun _ _ _ hAuth hHand => (hAuth.1.2 hHand).1
  eligible_approvers := fun _ _ _ hAuth hHand => (hAuth.1.2 hHand).2.1
  meets_old_threshold := fun _ _ _ hAuth hHand => (hAuth.1.2 hHand).2.2.1
  meets_new_threshold := fun _ _ _ hAuth hHand => (hAuth.1.2 hHand).2.2.2

/-- Kernel-proved Track IX `MultiAssetConservationLaw` across `(USD, EUR, JPY)`. -/
theorem clearingBusinessSpec_multiAssetConservation (corridor : CorridorProfile) :
    MultiAssetConservationLaw (clearingBusinessSpec corridor)
      ClearingState.totalAsset (fun s c => s.poolOf c ≥ 0) where
  step_conserved := fun s ev s' _ hAuth hTrans c => by
    subst hTrans
    refine ⟨hAuth.1.1.2.2.1 c, ?_⟩
    have hInv := hAuth.1.1.2.1
    cases c
    · exact hInv.1
    · exact hInv.2.1
    · exact hInv.2.2.1

/-- Kernel-proved Track IX `RoundingDirectionLaw` preventing adversarial
fractional FX dust extraction across arbitrary authorized traces. -/
theorem clearingBusinessSpec_roundingDirection (corridor : CorridorProfile) :
    RoundingDirectionLaw (clearingBusinessSpec corridor)
      ClearingState.roundingSurplus where
  step_monotone := fun _ _ _ _ hAuth hTrans => by
    subst hTrans
    exact hAuth.1.1.2.2.2

/-- Kernel-proved Track IX `PolicyLatticeLaw` for `clearingBusinessSpec`. -/
theorem clearingBusinessSpec_policyLattice (corridor : CorridorProfile) :
    PolicyLatticeLaw (clearingBusinessSpec corridor)
      (fun (_ : ClearingState) (ev : ClearingEvent) => aggregateVotes ev.policyVotes) :=
  withSealedGuard_policyLattice _ "clearing-policy-lattice"
    (fun (_ : ClearingState) (ev : ClearingEvent) => aggregateVotes ev.policyVotes)

/-- Certified `RuntimeMonitor` for `clearingBusinessSpec`. -/
def clearingMonitor (corridor : CorridorProfile) :
    RuntimeMonitor (clearingBusinessSpec corridor) where
  decideAuth := fun s ev =>
    decide (clearingBaseAuth corridor s ev) &&
    decide (clearingBaseInv (clearingStep corridor s ev)) &&
    decide (clearingConserved s (clearingStep corridor s ev)) &&
    decide ((clearingStep corridor s ev).roundingSurplus ≥ s.roundingSurplus) &&
    (!s.inHandover || jointQuorumSatisfied ev.approvers) &&
    votesFailClosedPermit ev.policyVotes
  applyStep := fun s ev => some (clearingStep corridor s ev)
  sound_auth := by
    intro s ev hTrue
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hTrue
    rcases hTrue with ⟨⟨⟨⟨⟨hBase, hInvNext⟩, hCons⟩, hRound⟩, hQuorum⟩, hVotes⟩
    refine ⟨⟨⟨hBase, hInvNext, hCons, hRound⟩, ?_⟩, ?_⟩
    · intro hHand
      cases hQ : hQuorum with
      | inl hFalse => rw [hHand] at hFalse; cases hFalse
      | inr hSat =>
        simp only [jointQuorumSatisfied, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hSat
        exact ⟨hSat.1.1.1, hSat.1.1.2, hSat.1.2, hSat.2⟩
    · unfold clearingPolicyLatticeGuard policyLatticeGuard failClosedAdmits
      dsimp only
      unfold votesFailClosedPermit at hVotes
      cases hAgg : aggregateVotes ev.policyVotes <;> simp [hAgg] at hVotes ⊢
  sound_step := fun _ _ _ _ h => (Option.some.inj h).symm

/-! ## 6. Constructive Backward Refutation Model (Split-Brain Handover Design) -/

/-- Compact state model for kernel backward refutation (`refuteBusinessThreats`)
exposing the classic live-reconfiguration split-brain defect: accepting an
old-epoch quorum alone during handover commits an epoch transition without
new-epoch consent. -/
structure ReconfigModelState where
  inHandover : Bool
  epochRotated : Bool
  splitBrainCommitted : Bool
  deriving DecidableEq, Repr

inductive ReconfigAction where
  | startHandover
  | commitOldEpochOnly
  | commitJointQuorum
  deriving DecidableEq, Repr

def buggyReconfigStep : ReconfigModelState → ReconfigAction → Option ReconfigModelState
  | s, .startHandover =>
      if s.inHandover = false && s.epochRotated = false then
        some { s with inHandover := true }
      else none
  | s, .commitOldEpochOnly =>
      if s.inHandover = true then
        some { inHandover := false, epochRotated := true, splitBrainCommitted := true }
      else none
  | s, .commitJointQuorum =>
      if s.inHandover = true then
        some { inHandover := false, epochRotated := true, splitBrainCommitted := false }
      else none

def buggyReconfigSpec : BusinessSpec ReconfigModelState ReconfigAction where
  name := "buggy-split-brain-reconfig"
  protocol :=
    { inv := fun _ => True
      authorized := fun _ _ => True
      transition := fun s a s' => buggyReconfigStep s a = some s'
      step_sound := fun _ _ _ _ _ _ => trivial }
  threats :=
    [ threat_query "split-brain-handover-commit" (s : ReconfigModelState)
        severity: "critical"
        ?- s.splitBrainCommitted ]

def reconfigInitState : ReconfigModelState :=
  { inHandover := false, epochRotated := false, splitBrainCommitted := false }

def reconfigAllStates : List ReconfigModelState :=
  [false, true].flatMap fun h =>
  [false, true].flatMap fun r =>
  [false, true].map fun sb =>
    { inHandover := h, epochRotated := r, splitBrainCommitted := sb }

def reconfigStepList (s : ReconfigModelState) :
    List (ReconfigAction × ReconfigModelState) :=
  ([.startHandover, .commitOldEpochOnly, .commitJointQuorum] : List ReconfigAction).filterMap fun a =>
    (buggyReconfigStep s a).map fun s' => (a, s')

def reconfigBackwardSys : BackwardSystem ReconfigModelState ReconfigAction where
  isInit := fun s => s == reconfigInitState
  stepRel := fun s a s' => (a, s') ∈ reconfigStepList s
  predecessors := forwardPredecessors reconfigAllStates reconfigStepList
  pred_sound := fun s' a s hMem =>
    forwardPredecessors_sound reconfigAllStates reconfigStepList s' a s hMem

def expectedSplitBrainTrace : AttackTrace ReconfigModelState ReconfigAction :=
  { initial := reconfigInitState
    steps :=
      [ (.startHandover, { inHandover := true, epochRotated := false, splitBrainCommitted := false })
      , (.commitOldEpochOnly, { inHandover := false, epochRotated := true, splitBrainCommitted := true }) ] }

/-- **Kernel Formal Refutation**: `refuteBusinessThreats` synthesizes the
2-step split-brain exploit (`startHandover → commitOldEpochOnly`) and disproves
safety of the buggy old-epoch-only handover design inside Lean's kernel. -/
theorem buggy_split_brain_refuted_in_kernel :
    ¬ (∀ s, Reachable reconfigBackwardSys.isInit reconfigBackwardSys.stepRel s →
        buggyReconfigSpec.anyThreatActive s = false) :=
  refuteBusinessThreats_disproves_safety
    buggyReconfigSpec reconfigBackwardSys reconfigAllStates 4 32
    expectedSplitBrainTrace (by decide)

/-! ## 7. Single-Source Quint/TLC Projection & Scheme Callsite Guard -/

/-- Bounded Quint state-machine projection (`QntSpec`) of `ClearingReconfigMop`
with automatic frame-condition synthesis and negated threat invariants. -/
def clearingQntSpec : QntSpec :=
  QntSpec.stack
    [ projectThreatInvariants
        [ ("split_brain_committed", .var "splitBrain")
        , ("negative_rounding_surplus", QntExpr.lt (.var "roundingSurplus") (.int 0))
        , ("usd_conservation_drift", QntExpr.not (QntExpr.eq (.var "usdTotal") (.int 100000))) ]
    , QntSpec.addActions
        [ { name := "startHandover"
            guards := [ QntExpr.not (.var "inHandover") ]
            updates := [ ("inHandover", .bool true) ] }
        , { name := "commitJointQuorum"
            guards :=
              [ .var "inHandover"
              , QntExpr.ge (.var "oldWeight") (.int 3)
              , QntExpr.ge (.var "newWeight") (.int 3) ]
            updates :=
              [ ("epoch", QntExpr.add (.var "epoch") (.int 1))
              , ("inHandover", .bool false)
              , ("splitBrain", .bool false) ] }
        , { name := "fxConvertFloor"
            guards := [ QntExpr.not (.var "inHandover") ]
            updates :=
              [ ("roundingSurplus", QntExpr.add (.var "roundingSurplus") (.int 1)) ] } ]
    , QntSpec.addVars
        [ { name := "epoch", ty := .int, init := .int 1 }
        , { name := "inHandover", ty := .bool, init := .bool false }
        , { name := "oldWeight", ty := .int, init := .int 4 }
        , { name := "newWeight", ty := .int, init := .int 4 }
        , { name := "usdTotal", ty := .int, init := .int 100000 }
        , { name := "roundingSurplus", ty := .int, init := .int 0 }
        , { name := "splitBrain", ty := .bool, init := .bool false } ]
    ] (QntSpec.empty "clearing_reconfig")

/-- Automatic frame-condition completeness proof for `clearingQntSpec`. -/
theorem clearingQntSpec_frames_untouched_slots :
    ∀ act ∈ clearingQntSpec.actions, ∀ v ∈ clearingQntSpec.vars,
      v.name ∈ act.updatedVars ∨ v.name ∈ clearingQntSpec.frameVars act := by
  intro act _ v hv
  exact frameVars_cover_all_vars clearingQntSpec act v hv

/-- Non-SMT Quint + TLC orchestration policy (`Zero-CLI TS` + explicit-state `TLC`,
Apalache Z3 disabled by default). -/
def clearingOrchestratorConfig : OrchestratorConfig :=
  { enableZeroCli := true
    preferRustFuzz := false
    enableTlcEscalation := true
    enableApalacheEscalation := false
    stopOnFirstViolation := true
    maxSamples := 400
    maxSteps := 12
    seed := 42 }

def clearingQntSource : String := clearingQntSpec.emitModule

/-- Scheme production callsite guard confirming that any Gerbil Scheme landing
borrowing authoritative clearing epoch state via `(clearing-epoch-state-ref`
checks `clearing-joint-quorum?` within the next 3 lines before committing. -/
def schemeClearingGuard : CallsiteGuardSpec :=
  { calleeTokens := ["(clearing-epoch-state-ref"]
    guardTokens := ["clearing-joint-quorum?"]
    windowLines := 3 }

end VerticalPooSpec.Vertical.FinancialServices.ClearingReconfigMop
