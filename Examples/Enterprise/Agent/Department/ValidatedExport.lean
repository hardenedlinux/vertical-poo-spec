import VerticalPooSpec.Functional.Capabilities
import Examples.Enterprise.Agent.Department.Simulation

namespace VerticalPooSpec.DepartmentSynthesisValidatedExport

open VerticalPooSpec.DepartmentSynthesisExample

/-- Export the exact context supplied at each pre-admission boundary. -/
def manifest
    (owner : VerticalPooSpec.Functional.Program VerticalPooSpec.DepartmentSynthesisExample.model VerticalPooSpec.DepartmentSynthesisExample.schema :=
      VerticalPooSpec.DepartmentSynthesisExample.program) : Except String VerticalPooSpec.Transport.Manifest := do
  let mut rows : List VerticalPooSpec.Transport.Case := []
  for (name, root, state, attempts, _) in (cases (programContext := owner)) do
    for ((req, _), index) in ((replay (programContext := owner)) root state attempts).1.zipIdx do
      let row ← owner.case
          s!"{name}-step-{index}" root root req entities
      rows := rows ++ [row]
  VerticalPooSpec.SchemaJson.manifest schema rows

end VerticalPooSpec.DepartmentSynthesisValidatedExport
