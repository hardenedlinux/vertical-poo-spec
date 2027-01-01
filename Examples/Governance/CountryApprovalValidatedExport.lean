import VerticalPooSpec.SchemaJson
import Examples.Governance.CountryApprovalExport

namespace VerticalPooSpec.CountryApprovalValidatedExport

def manifest
    (owner : VerticalPooSpec.Functional.Program VerticalPooSpec.CountryApprovalExample.model VerticalPooSpec.CountryApprovalExample.schema :=
      VerticalPooSpec.CountryApprovalExample.program) : Except String VerticalPooSpec.Transport.Manifest := do
  let rows ← (VerticalPooSpec.CountryApprovalExport.rows (owner := owner))
  VerticalPooSpec.SchemaJson.manifest
    VerticalPooSpec.CountryApprovalExample.schema rows

end VerticalPooSpec.CountryApprovalValidatedExport
