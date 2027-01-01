import VerticalPooSpec.Functional.Capabilities
import Examples.Enterprise.Procurement.DelegatedApproval

namespace VerticalPooSpec.DelegatedApprovalExport

open VerticalPooSpec.DelegatedApprovalExample

def manifest
    (owner : VerticalPooSpec.Functional.Program VerticalPooSpec.DelegatedApprovalExample.delegatedModel VerticalPooSpec.DelegatedApprovalExample.delegatedSchema :=
      VerticalPooSpec.DelegatedApprovalExample.delegatedProgram) : Except String VerticalPooSpec.Transport.Manifest := do
  let exported ← delegatedCases.mapM fun (name, root, req, _) =>
    owner.case name root.toLower root req delegatedEntities
  return { cases := exported }

end VerticalPooSpec.DelegatedApprovalExport
