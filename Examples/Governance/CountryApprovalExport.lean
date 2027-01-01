import VerticalPooSpec.Functional.Capabilities
import Examples.Governance.CountryApproval

namespace VerticalPooSpec.CountryApprovalExport

open VerticalPooSpec.CountryApprovalExample

def rows
    (owner : VerticalPooSpec.Functional.Program VerticalPooSpec.CountryApprovalExample.model VerticalPooSpec.CountryApprovalExample.schema :=
      VerticalPooSpec.CountryApprovalExample.program) : Except String (List VerticalPooSpec.Transport.Case) :=
  cases.mapM fun (name, root, req, _) =>
    owner.case name root.toLower root req entities

def manifest
    (owner : VerticalPooSpec.Functional.Program VerticalPooSpec.CountryApprovalExample.model VerticalPooSpec.CountryApprovalExample.schema :=
      VerticalPooSpec.CountryApprovalExample.program) : Except String VerticalPooSpec.Transport.Manifest := do
  let exported ← (rows (owner := owner))
  return { cases := exported }

end VerticalPooSpec.CountryApprovalExport
