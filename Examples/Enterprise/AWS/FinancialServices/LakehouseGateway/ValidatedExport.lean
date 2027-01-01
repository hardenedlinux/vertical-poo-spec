import VerticalPooSpec.Functional.Capabilities
import Examples.Enterprise.AWS.FinancialServices.LakehouseGateway.LakehouseGateway
import VerticalPooSpec.SchemaJson

namespace VerticalPooSpec.LakehouseGatewayValidatedExport

open VerticalPooSpec.LakehouseGatewayExample

def manifest
    (owner : VerticalPooSpec.Functional.Program VerticalPooSpec.LakehouseGatewayExample.model VerticalPooSpec.LakehouseGatewayExample.schema :=
      VerticalPooSpec.LakehouseGatewayExample.program) : Except String VerticalPooSpec.Transport.Manifest := do
  let mut rows : List VerticalPooSpec.Transport.Case := []
  for (name, user, action, location, _) in sourceCases do
    let source ← owner.case
        name "source-combined" "SourceCombined" (request user action location) entities
    let hardened ← owner.case
        s!"hardened-{name}" "fail-closed" "FailClosed" (request user action location) entities
    rows := rows ++ [source, hardened]
  for (label, location) in [("missing", none), ("unknown", some "UNKNOWN")] do
    for root in ["SourceCombined", "FailClosed"] do
      let row ← owner.case
          s!"{root.toLower}-{label}-geography" root.toLower root (request adjusterUS queryClaims location) entities
      rows := rows ++ [row]
  VerticalPooSpec.SchemaJson.manifest schema rows

end VerticalPooSpec.LakehouseGatewayValidatedExport
