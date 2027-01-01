import VerticalPooSpec.PolicyJson
import Examples.Governance.TicketSharing

/-! Export the editable ticket-sharing templates beside their Lean-linked policies. -/

namespace VerticalPooSpec.TemplateSourceExport

open VerticalPooSpec.TicketSharingExample

theorem duplicateLinkIdsRejected :
    (match VerticalPooSpec.PolicyJson.templateSet postureTemplates
      (links ++ [linked "alice-ticket-a" "contributor" alice ticketA]) with
     | .error .duplicateTemplateLinkId => true
     | _ => false) = true := by
  native_decide

def bundle : Except String Lean.Json := do
  let source ←
    (VerticalPooSpec.PolicyJson.templateSet revised.templates revised.links).mapError reprStr
  let materialized ←
    (VerticalPooSpec.PolicyJson.policySet revised.validated.policies).mapError reprStr
  return Lean.Json.mkObj [("source", source), ("materialized", materialized)]

/-- Keep the viewer grant static while contributor grants remain linked. -/
def staticViewer : Cedar.Spec.Policy :=
  (viewer.link? "bob-ticket-a" (slotEnv bob ticketA)).toOption.get (by native_decide)

def contributorLinks : Cedar.Spec.TemplateLinkedPolicies :=
  links.filter fun link => link.id != "bob-ticket-a"

def contributorTemplates : Cedar.Spec.Templates :=
  Cedar.Data.Map.make [("contributor", postureContributor)]

theorem unlinkedTemplateRejected :
    (match VerticalPooSpec.PolicyJson.sourceSet [staticViewer] postureTemplates contributorLinks with
     | .error (.unlinkedTemplateId "viewer") => true
     | _ => false) = true := by
  native_decide

theorem staticLinkCollisionRejected :
    (match VerticalPooSpec.PolicyJson.sourceSet [staticViewer] postureTemplates links with
     | .error (.duplicatePolicyId "bob-ticket-a") => true
     | _ => false) = true := by
  native_decide

def mixedBundle : Except String Lean.Json := do
  let source ←
    (VerticalPooSpec.PolicyJson.sourceSet [staticViewer] contributorTemplates contributorLinks).mapError
      reprStr
  let materialized ←
    (VerticalPooSpec.PolicyJson.policySet revised.validated.policies).mapError reprStr
  return Lean.Json.mkObj [("source", source), ("materialized", materialized)]

end VerticalPooSpec.TemplateSourceExport

def main (args : List String) : IO Unit := do
  let result ← match args with
    | [] => pure VerticalPooSpec.TemplateSourceExport.bundle
    | ["mixed"] => pure VerticalPooSpec.TemplateSourceExport.mixedBundle
    | _ => throw (IO.userError "usage: TemplateSourceExport [mixed]")
  match result with
  | .ok json => IO.println json.compress
  | .error error => throw (IO.userError error)
