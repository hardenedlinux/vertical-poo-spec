import VerticalPooSpec.Functional.Capabilities
import Examples.Enterprise.Vehicle.Mission.SuccessorBoundary

/-! Export the named successor decisions and their materialized Cedar revisions. -/

namespace VerticalPooSpec.SuccessorBoundaryExport

open VerticalPooSpec.SuccessorBoundaryExample

def manifest
    (owner : VerticalPooSpec.Functional.Program VerticalPooSpec.SuccessorBoundaryExample.model VerticalPooSpec.SuccessorBoundaryExample.schema :=
      VerticalPooSpec.SuccessorBoundaryExample.program) : Except String VerticalPooSpec.Transport.Manifest := do
  let mut rows : List VerticalPooSpec.Transport.Case := []
  for (name, root, action, candidate, _) in cases ++ matrixCases do
    let receipt ← owner.case
        name root.toLower root (request action candidate) entities
    rows := rows ++ [receipt]
  for (name, req) in [
      ("current-missing-mission-summary", missingMissionSummary),
      ("current-missing-witness-id", missingWitnessId)] do
    let receipt ← owner.case name "current" "Current" req entities
    rows := rows ++ [receipt]
  return { cases := rows }

end VerticalPooSpec.SuccessorBoundaryExport
