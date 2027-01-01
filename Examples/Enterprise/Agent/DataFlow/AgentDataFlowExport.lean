import Examples.Enterprise.Agent.DataFlow.AgentDataFlow

namespace VerticalPooSpec.AgentDataFlowExport

open VerticalPooSpec.AgentDataFlowExample

def wellFormedRows
    (owner : VerticalPooSpec.Functional.Program VerticalPooSpec.AgentDataFlowExample.dataModel VerticalPooSpec.AgentDataFlowExample.dataSchema :=
      VerticalPooSpec.AgentDataFlowExample.program) : Except String (List VerticalPooSpec.Transport.Case) := do
  let rows ← LeanPoo.Functional.Validation.traverse
    (fun (name, readRoot, publishRoot, source, repo, origin, approver, approved, _) =>
      LeanPoo.Functional.Validation.traverse (fun ((root, req), index) =>
        owner.case s!"{name}-layer-{index}" root.toLower root req dataEntities)
        (checks readRoot publishRoot source repo origin approver approved).zipIdx) cases
  return rows.flatten

def manifest
    (owner : VerticalPooSpec.Functional.Program VerticalPooSpec.AgentDataFlowExample.dataModel VerticalPooSpec.AgentDataFlowExample.dataSchema :=
      VerticalPooSpec.AgentDataFlowExample.program) : Except String VerticalPooSpec.Transport.Manifest := do
  let rows ← (wellFormedRows (owner := owner))
  let malformed ← LeanPoo.Functional.Validation.traverse (fun ((root, req), index) =>
    owner.case s!"malformed-review-layer-{index}" root.toLower root req dataEntities)
    malformedChecks.zipIdx
  return { cases := (rows ++ malformed) }

end VerticalPooSpec.AgentDataFlowExport
