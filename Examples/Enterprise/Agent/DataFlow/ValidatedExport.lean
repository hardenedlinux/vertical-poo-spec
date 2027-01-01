import VerticalPooSpec.SchemaJson
import Examples.Enterprise.Agent.DataFlow.AgentDataFlowExport

namespace VerticalPooSpec.AgentDataFlowValidatedExport

open VerticalPooSpec.AgentDataFlowExample
open VerticalPooSpec.AgentDelegationExample

/-- Replay identical allow and deny requests through both construction roots. -/
def dispatchComparisonRows
    (owner : VerticalPooSpec.Functional.Program VerticalPooSpec.AgentDataFlowExample.dataModel VerticalPooSpec.AgentDataFlowExample.dataSchema :=
      VerticalPooSpec.AgentDataFlowExample.program) : Except String (List VerticalPooSpec.Transport.Case) := do
  let requests := [
    ("allow", publishRequest publicDoc publicRepo admin reviewer true),
    ("deny", publishRequest internalDoc publicRepo admin reviewer true)]
  let rows ← LeanPoo.Functional.Validation.traverse (fun (label, req) =>
    LeanPoo.Functional.Validation.traverse (fun root =>
      owner.case s!"dispatch-{label}-{root.toLower}" root.toLower root req dataEntities)
      ["PublishGoverned", "PublishDispatched"]) requests
  return rows.flatten

def manifest
    (owner : VerticalPooSpec.Functional.Program VerticalPooSpec.AgentDataFlowExample.dataModel VerticalPooSpec.AgentDataFlowExample.dataSchema :=
      VerticalPooSpec.AgentDataFlowExample.program) : Except String VerticalPooSpec.Transport.Manifest := do
  let rows ← (VerticalPooSpec.AgentDataFlowExport.wellFormedRows (owner := owner))
  let comparisons ← (dispatchComparisonRows (owner := owner))
  VerticalPooSpec.SchemaJson.manifest
    dataSchema (rows ++ comparisons)

end VerticalPooSpec.AgentDataFlowValidatedExport
