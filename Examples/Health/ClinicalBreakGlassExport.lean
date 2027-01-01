import VerticalPooSpec.Functional.Capabilities
import VerticalPooSpec.PolicyJson
import Examples.Health.ClinicalBreakGlass

/-! Export clinical POO revisions and Lean-computed authorization receipts. -/

namespace VerticalPooSpec.ClinicalBreakGlassExport

open VerticalPooSpec.ClinicalBreakGlassExample

def manifest
    (owner : VerticalPooSpec.Functional.Program VerticalPooSpec.ClinicalBreakGlassExample.model VerticalPooSpec.ClinicalBreakGlassExample.schema :=
      VerticalPooSpec.ClinicalBreakGlassExample.program) : Except String VerticalPooSpec.Transport.Manifest := do
  let integrated ← cases.mapM fun (name, req, _) =>
    owner.case name "clinical-integrated" "Integrated" req entities
  let before ← owner.case
      "pre-integration-broad-permit" "clinical-emergency" "Emergency" (request remoteRecord {}) entities
  let preference ← owner.case
      "preference-released" "clinical-integrated" "Integrated" (request restrictedRecord {}) unrestrictedEntities
  return { cases := (before :: integrated ++ [preference]) }

end VerticalPooSpec.ClinicalBreakGlassExport
