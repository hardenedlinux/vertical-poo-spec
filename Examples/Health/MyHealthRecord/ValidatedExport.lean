import VerticalPooSpec.Functional.Capabilities
import Examples.Health.MyHealthRecord.Lifecycle

/-! Export the same finite consumer-platform decisions to official Cedar. -/

namespace VerticalPooSpec.MyHealthRecordExample.ValidatedExport

open VerticalPooSpec.MyHealthRecordExample

def manifest
    (owner : VerticalPooSpec.Functional.Program VerticalPooSpec.MyHealthRecordExample.model VerticalPooSpec.MyHealthRecordExample.schema :=
      VerticalPooSpec.MyHealthRecordExample.program) : Except String VerticalPooSpec.Transport.Manifest := do
  let rows ← cases.mapM fun (name, root, req, _) =>
    owner.case name root root req entities
  VerticalPooSpec.SchemaJson.manifest schema rows

end VerticalPooSpec.MyHealthRecordExample.ValidatedExport
