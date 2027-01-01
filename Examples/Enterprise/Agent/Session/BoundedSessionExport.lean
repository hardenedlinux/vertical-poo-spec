import VerticalPooSpec.Functional.Capabilities
import Examples.Enterprise.Agent.Session.BoundedSession

/-! Export every step with its pre-admission session facts and materialized POO root. -/

namespace VerticalPooSpec.BoundedSessionExport

open VerticalPooSpec.BoundedSessionExample

def manifest
    (owner : VerticalPooSpec.Functional.Program VerticalPooSpec.BoundedSessionExample.model VerticalPooSpec.BoundedSessionExample.schema :=
      VerticalPooSpec.BoundedSessionExample.program) : Except String VerticalPooSpec.Transport.Manifest := do
  let mut rows : List VerticalPooSpec.Transport.Case := []
  for (name, root, initial, attempts, _) in cases do
    for ((req, _), index) in ((replay (programContext := owner)) root initial attempts).1.zipIdx do
      let receipt ← owner.case
          s!"{name}-step-{index}" root.toLower root req entities
      rows := rows ++ [receipt]
  return { cases := rows }

end VerticalPooSpec.BoundedSessionExport
