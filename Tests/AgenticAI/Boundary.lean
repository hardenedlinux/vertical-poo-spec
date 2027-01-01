import VerticalPooSpec.AgenticAI.Boundary
import VerticalPooSpec.Data.CumulativeDisclosure
import VerticalPooSpec.Admission.OperationIdentity

namespace Tests.AgenticAI.Boundary

open VerticalPooSpec.AgenticAI

def delta : SelectionDelta :=
  { before := ["p1", "p2", "p3"], after := ["p1", "p2"] }

def candidates : List String := ["p1", "p2"]

def reordered : SelectionDelta :=
  { before := ["p1", "p2"], after := ["p2", "p1"] }

def selection : BoundaryFacts :=
  { action := .selectionMutation, sink := .sharedWorkspace,
    intendedSelection := some delta, observedSelection := some delta,
    candidateIds := candidates, outputBound := true, audienceAllowed := true }

theorem selectionRequiresObservedSurvivors :
    admitted selection = true ∧
    admitted { selection with observedSelection := none } = false ∧
    admitted { selection with candidateIds := ["p1"] } = false ∧
    admitted { { selection with intendedSelection := some reordered } with
      observedSelection := some reordered } = false ∧
    admitted { selection with action := .contentWrite } = false := by
  native_decide

theorem sinkAndBaseChecksCannotBeOverridden :
    admitted { selection with audienceAllowed := false } = false ∧
    admitted { selection with outputBound := false } = false ∧
    admitted { selection with sink := .remoteModel } = false ∧
    admitted { { selection with sink := .remoteModel } with
      remoteModelApproved := true } = true := by
  native_decide

/-- A workspace edit and a second-channel tool response can each preserve two
candidates in isolation while their shared history singles out one. -/
theorem isolatedChannelsAdmitButSharedHistoryRefuses :
    let initial : VerticalPooSpec.Data.CumulativeDisclosure.Ledger := ⟨["p1", "p2", "p3"], 2⟩
    let workspace := ["p1", "p2"]
    let tool := ["p2", "p3"]
    initial.admits workspace = true ∧ initial.admits tool = true ∧
      (initial.record workspace).bind (fun next => next.record tool) = none ∧
      (initial.record tool).bind (fun next => next.record workspace) = none := by
  decide

end Tests.AgenticAI.Boundary


#print axioms VerticalPooSpec.Admission.OperationLedger.reserved_operation_refused
#print axioms VerticalPooSpec.Admission.retired_cut_refused
#print axioms VerticalPooSpec.Admission.receive_requires_exact_current_effect
#print axioms VerticalPooSpec.Admission.reconciliation_requires_independent_exact_binding
#print axioms VerticalPooSpec.Admission.dispatch_invocation_fences_and_reserves
#print axioms VerticalPooSpec.Admission.sender_commit_retains_all_components
#print axioms VerticalPooSpec.Admission.restored_receiver_refuses_old_cut
#print axioms VerticalPooSpec.Admission.conflicting_settlement_refused
#print axioms VerticalPooSpec.Admission.settlement_invocation_preserves_sender
#print axioms VerticalPooSpec.Admission.matching_settlement_idempotent


#print axioms VerticalPooSpec.Admission.provider_receipt_preserves_reservation
#print axioms VerticalPooSpec.Admission.acknowledged_fence_survives_remote_reopen

open VerticalPooSpec.Admission in
theorem staleReplicaCanAcceptPreviouslyUnseenOperation :
    let old : ReceiverCut := ⟨"sink", 7⟩
    let current : ReceiverCut := ⟨"sink", 8⟩
    let request : DispatchBinding := ⟨⟨"new-operation"⟩, "exact-effect", old⟩
    (receiveDispatch old request request {}).isSome = true ∧
      receiveDispatch current request request {} = none := by
  decide

#print axioms VerticalPooSpec.Admission.promotion_retains_acknowledged_image
#print axioms VerticalPooSpec.Admission.promoted_receiver_rejects_retired_cut
#print axioms VerticalPooSpec.Admission.promoted_sender_preserves_no_retry
#print axioms VerticalPooSpec.Admission.promoted_sender_retains_settlements
#print axioms VerticalPooSpec.Admission.missing_settlement_refuses_promotion
