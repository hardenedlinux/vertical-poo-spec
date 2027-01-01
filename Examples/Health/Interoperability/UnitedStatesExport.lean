import VerticalPooSpec.Functional.Capabilities
import Examples.Health.Interoperability.UnitedStatesAdmission

/-! Export the finite payer-exchange decisions to official Cedar Rust. -/

namespace VerticalPooSpec.UnitedStatesPayerExample.ValidatedExport

open VerticalPooSpec.UnitedStatesPayerExample

def manifest
    (owner : VerticalPooSpec.Functional.Program VerticalPooSpec.UnitedStatesPayerExample.model VerticalPooSpec.UnitedStatesPayerExample.schema :=
      VerticalPooSpec.UnitedStatesPayerExample.program) : Except String VerticalPooSpec.Transport.Manifest := do
  let rows ← cases.mapM fun (name, root, req, _) =>
    owner.case name root root req entities
  let projected ← Admission.projectedCases.mapM fun (name, req, _) =>
    owner.case name "Governed" "Governed" req entities
  VerticalPooSpec.SchemaJson.manifest schema (rows ++ projected)

end VerticalPooSpec.UnitedStatesPayerExample.ValidatedExport
