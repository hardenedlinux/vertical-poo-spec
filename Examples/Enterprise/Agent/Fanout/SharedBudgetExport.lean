import VerticalPooSpec.Functional.Capabilities
import Examples.Enterprise.Agent.Fanout.SharedBudget

/-! Export each admitted or rejected proposal with its pre-admission ledger. -/

namespace VerticalPooSpec.SharedBudgetExport

open VerticalPooSpec.SharedBudgetExample

def manifest
    (owner : VerticalPooSpec.Functional.Program VerticalPooSpec.SharedBudgetExample.model VerticalPooSpec.SharedBudgetExample.schema :=
      VerticalPooSpec.SharedBudgetExample.program) : Except String VerticalPooSpec.Transport.Manifest := do
  let mut rows : List VerticalPooSpec.Transport.Case := []
  for (name, root, initial, workers, _) in cases do
    for ((req, _), index) in ((replay (programContext := owner)) root initial workers).1.zipIdx do
      let receipt ← owner.case
          s!"{name}-step-{index}" root.toLower root req entities
      rows := rows ++ [receipt]
  for (name, root, req) in [
      ("missing-local-base", "Base", missingLocal),
      ("missing-local-integrated", "Integrated", missingLocal),
      ("missing-shared-integrated", "Integrated", missingShared)] do
    let receipt ← owner.case name root.toLower root req entities
    rows := rows ++ [receipt]
  return { cases := rows }

end VerticalPooSpec.SharedBudgetExport
