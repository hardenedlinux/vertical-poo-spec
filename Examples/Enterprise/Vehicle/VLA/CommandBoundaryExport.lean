import VerticalPooSpec.Functional.Capabilities
import Examples.Enterprise.Vehicle.VLA.CommandBoundary

/-! Export the same named decisions and materialized policy revisions. -/

namespace VerticalPooSpec.VlaCommandBoundaryExport

open VerticalPooSpec.VlaCommandBoundaryExample

def manifest
    (owner : VerticalPooSpec.Functional.Program VerticalPooSpec.VlaCommandBoundaryExample.model VerticalPooSpec.VlaCommandBoundaryExample.schema :=
      VerticalPooSpec.VlaCommandBoundaryExample.program) : Except String VerticalPooSpec.Transport.Manifest := do
  let mut rows : List VerticalPooSpec.Transport.Case := []
  for (name, root, action, segment, facts, _) in cases do
    let receipt ← owner.case
        name root.toLower root (request action segment facts) entities
    rows := rows ++ [receipt]
  return { cases := rows }

end VerticalPooSpec.VlaCommandBoundaryExport
