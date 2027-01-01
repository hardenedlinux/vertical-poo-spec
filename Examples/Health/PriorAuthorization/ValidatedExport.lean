import VerticalPooSpec.Functional.Reuse
import Examples.Health.PriorAuthorization.PriorAuthorization

namespace VerticalPooSpec.PriorAuthorizationValidatedExport

open VerticalPooSpec.PriorAuthorizationExample

/-- Every request is captured immediately before its proposed admission. -/
def manifest
    (owner : VerticalPooSpec.Functional.Program VerticalPooSpec.PriorAuthorizationExample.model VerticalPooSpec.PriorAuthorizationExample.schema :=
      VerticalPooSpec.PriorAuthorizationExample.program) : Except String VerticalPooSpec.Transport.Manifest := do
  let source := owner
  let inputs : List VerticalPooSpec.Functional.AuthorizationInput :=
    (cases (programContext := owner)).flatMap fun (name, root, state, attempts, _) =>
      ((replay (programContext := owner)) root state attempts).1.zipIdx.map fun ((req, _), index) =>
        ⟨s!"{name}-step-{index}", root, root, req, entities⟩
  let rows ← source.cases inputs
  VerticalPooSpec.SchemaJson.manifest schema rows

/-- Raw Cedar replay of a malformed request that schema validation rejects.
    It checks the final positive grant's fail-closed behavior as well. -/
def malformedManifest
    (owner : VerticalPooSpec.Functional.Program VerticalPooSpec.PriorAuthorizationExample.model VerticalPooSpec.PriorAuthorizationExample.schema :=
      VerticalPooSpec.PriorAuthorizationExample.program) : Except String VerticalPooSpec.Transport.Manifest := do
  let row ← owner.case "missing-disclosure-fact" "Governed" "Governed"
    missingDisclosureFact entities
  return { cases := [row] }

end VerticalPooSpec.PriorAuthorizationValidatedExport
