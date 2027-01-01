import VerticalPooSpec.SchemaJson
import Examples.Governance.AttestedDataAccessExport

namespace VerticalPooSpec.AttestedViewsValidatedExport

def manifest
    (owner : VerticalPooSpec.Functional.Program VerticalPooSpec.AttestedDataAccessExample.model VerticalPooSpec.AttestedDataAccessExample.schema :=
      VerticalPooSpec.AttestedDataAccessExample.program) : Except String VerticalPooSpec.Transport.Manifest := do
  let rows ← (VerticalPooSpec.AttestedDataAccessExport.rows (owner := owner))
  VerticalPooSpec.SchemaJson.manifest
    VerticalPooSpec.AttestedDataAccessExample.schema rows

end VerticalPooSpec.AttestedViewsValidatedExport
