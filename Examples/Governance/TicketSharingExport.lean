import VerticalPooSpec.Functional.Capabilities
import VerticalPooSpec.Functional.CompilationJson
import VerticalPooSpec.PolicyJson
import Examples.Governance.TicketSharing

/-! Machine-readable cases computed from the Lean POO/Cedar source objects. -/

namespace VerticalPooSpec.TicketSharingExport

open VerticalPooSpec.TicketSharingExample

theorem unsupportedScopeRejected :
    (match PolicyJson.policy
      { Cedar.Spec.Policy.allowAll with
        actionScope := .actionScope (.is actionType) } with
     | .error (.unsupportedScope _) => true
     | _ => false) = true := by
  native_decide

theorem duplicateIdsRejected :
    (match PolicyJson.policySet [Cedar.Spec.Policy.allowAll,
      Cedar.Spec.Policy.allowAll] with
     | .error (.duplicatePolicyId _) => true
     | _ => false) = true := by
  native_decide

private def case {model : VerticalPooSpec.PolicyModules.Model}
    (source : VerticalPooSpec.Functional.Program model schema) (name root : String)
    (req : Cedar.Spec.Request) (store : Cedar.Spec.Entities) :
    Except String VerticalPooSpec.Transport.Case :=
  source.case name root.toLower root req store

def manifest (source : VerticalPooSpec.Functional.Program model schema ×
    VerticalPooSpec.Functional.Program expandedModel schema := (VerticalPooSpec.TicketSharingExample.program, VerticalPooSpec.TicketSharingExample.expandedProgram)) : Except String VerticalPooSpec.Transport.Manifest := do
  let baselineCases ← List.mapM (fun (name, root, req, store) =>
    case source.1 name root req store) [
    ("published-alice", "Published", request alice ticketA false, entities),
    ("posture-untrusted", "Posture", request alice ticketA false, entities),
    ("posture-trusted", "Posture", request alice ticketA true, entities),
    ("posture-viewer", "Posture", request bob ticketA false, entities),
    ("posture-closed", "Posture", request alice ticketA true, closedEntities),
    ("revoked-bob", "Revoked", request bob ticketB true, entities),
    ("revoked-viewer", "Revoked", request bob ticketA false, entities)]
  let newGrant ← case source.2 "expanded-alice" "Expanded"
    (request alice ticketB true) entities
  let stillRevoked ← case source.2 "expanded-bob" "Expanded"
    (request bob ticketB true) entities
  return { cases := (baselineCases ++ [newGrant, stillRevoked]) }

end VerticalPooSpec.TicketSharingExport
