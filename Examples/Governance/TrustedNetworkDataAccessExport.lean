import VerticalPooSpec.Functional.Capabilities
import Examples.Governance.TrustedNetworkDataAccess

namespace VerticalPooSpec.TrustedNetworkDataAccessExport

open VerticalPooSpec.TrustedNetworkDataAccessExample

def rows
    (owner : VerticalPooSpec.Functional.Program VerticalPooSpec.TrustedNetworkDataAccessExample.networkModel VerticalPooSpec.TrustedNetworkDataAccessExample.networkSchema :=
      VerticalPooSpec.TrustedNetworkDataAccessExample.networkProgram) : Except String (List VerticalPooSpec.Transport.Case) :=
  cases.mapM fun (name, root, req, _) =>
    owner.case name root.toLower root req networkEntities

def manifest
    (owner : VerticalPooSpec.Functional.Program VerticalPooSpec.TrustedNetworkDataAccessExample.networkModel VerticalPooSpec.TrustedNetworkDataAccessExample.networkSchema :=
      VerticalPooSpec.TrustedNetworkDataAccessExample.networkProgram) : Except String VerticalPooSpec.Transport.Manifest := do
  let exported ← (rows (owner := owner))
  return { cases := exported }

end VerticalPooSpec.TrustedNetworkDataAccessExport
