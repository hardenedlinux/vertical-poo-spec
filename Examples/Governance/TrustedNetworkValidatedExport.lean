import VerticalPooSpec.SchemaJson
import Examples.Governance.TrustedNetworkDataAccessExport

namespace VerticalPooSpec.TrustedNetworkValidatedExport

def manifest
    (owner : VerticalPooSpec.Functional.Program VerticalPooSpec.TrustedNetworkDataAccessExample.networkModel VerticalPooSpec.TrustedNetworkDataAccessExample.networkSchema :=
      VerticalPooSpec.TrustedNetworkDataAccessExample.networkProgram) : Except String VerticalPooSpec.Transport.Manifest := do
  let rows ← (VerticalPooSpec.TrustedNetworkDataAccessExport.rows (owner := owner))
  VerticalPooSpec.SchemaJson.manifest
    VerticalPooSpec.TrustedNetworkDataAccessExample.networkSchema rows

end VerticalPooSpec.TrustedNetworkValidatedExport
