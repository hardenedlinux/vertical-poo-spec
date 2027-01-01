import VerticalPooSpec.Functional.Reuse
import Examples.Enterprise.Agent.Fanout.CrossAgentEgress

namespace VerticalPooSpec.CrossAgentEgressValidatedExport

open VerticalPooSpec.CrossAgentEgressExample

/-- Export each request with the exact ledger facts seen before admission. -/
def manifest
    (owner : VerticalPooSpec.Functional.Program VerticalPooSpec.CrossAgentEgressExample.model VerticalPooSpec.CrossAgentEgressExample.schema :=
      VerticalPooSpec.CrossAgentEgressExample.program) : Except String VerticalPooSpec.Transport.Manifest := do
  let source := owner
  let inputs : List VerticalPooSpec.Functional.AuthorizationInput :=
    cases.flatMap fun (name, root, view, attempts, _) =>
      ((replay (programContext := owner)) root view {} attempts).1.zipIdx.map fun ((req, _), index) =>
        ⟨s!"{name}-step-{index}", root, root, req, entities⟩
  let rows ← source.cases inputs
  VerticalPooSpec.SchemaJson.manifest schema rows

end VerticalPooSpec.CrossAgentEgressValidatedExport
