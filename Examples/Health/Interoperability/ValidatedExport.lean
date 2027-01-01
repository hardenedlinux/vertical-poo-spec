import VerticalPooSpec.Functional.Capabilities
import Examples.Health.Interoperability.Admission

/-! Export the finite upload decisions to official Cedar Rust. -/

namespace VerticalPooSpec.AustralianEMRExample.ValidatedExport

open VerticalPooSpec.AustralianEMRExample

def manifest
    (owner : VerticalPooSpec.Functional.Program VerticalPooSpec.AustralianEMRExample.model VerticalPooSpec.AustralianEMRExample.schema :=
      VerticalPooSpec.AustralianEMRExample.program) : Except String VerticalPooSpec.Transport.Manifest := do
  let rows ← cases.mapM fun (name, root, req, _) =>
    owner.case name root root req entities
  let projected ← Admission.projectedCases.mapM fun (name, req, _) =>
    owner.case name "Governed" "Governed" req entities
  VerticalPooSpec.SchemaJson.manifest schema (rows ++ projected)

end VerticalPooSpec.AustralianEMRExample.ValidatedExport
