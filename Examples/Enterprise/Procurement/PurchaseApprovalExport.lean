import VerticalPooSpec.Functional.Capabilities
import Examples.Enterprise.Procurement.PurchaseApproval

namespace VerticalPooSpec.PurchaseApprovalExport

open VerticalPooSpec.PurchaseApprovalExample

def manifest
    (owner : VerticalPooSpec.Functional.Program VerticalPooSpec.PurchaseApprovalExample.model VerticalPooSpec.PurchaseApprovalExample.schema :=
      VerticalPooSpec.PurchaseApprovalExample.program) : Except String VerticalPooSpec.Transport.Manifest := do
  let exported ← cases.mapM fun (name, root, req, _) =>
    owner.case name root.toLower root req entities
  return { cases := exported }

end VerticalPooSpec.PurchaseApprovalExport
