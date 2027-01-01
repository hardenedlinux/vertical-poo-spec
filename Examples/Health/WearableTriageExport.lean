import VerticalPooSpec.Functional.Capabilities
import Examples.Health.WearableTriage

/-! Export each stage of a two-decision remote monitoring flow to Cedar. -/

namespace VerticalPooSpec.WearableTriageExport

open VerticalPooSpec.WearableTriageExample

def manifest
    (owner : VerticalPooSpec.Functional.Program VerticalPooSpec.WearableTriageExample.model VerticalPooSpec.WearableTriageExample.schema :=
      VerticalPooSpec.WearableTriageExample.program) : Except String VerticalPooSpec.Transport.Manifest := do
  let mut rows : List VerticalPooSpec.Transport.Case := []
  for (name, root, observation, facts, _) in cases do
    for ((_, request), index) in (checks root observation facts).zipIdx do
      let receipt ← owner.case
          s!"{name}-layer-{index}" root.toLower root request entities
      rows := rows ++ [receipt]
  return { cases := rows }

end VerticalPooSpec.WearableTriageExport
