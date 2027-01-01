import VerticalPooSpec.Functional.Capabilities
import Examples.Enterprise.AWS.AgenticPlatform.Expense.Expense
import VerticalPooSpec.SchemaJson

namespace VerticalPooSpec.AWS.Expense.ValidatedExport

open VerticalPooSpec.AWS.Expense

def manifest
    (owner : VerticalPooSpec.Functional.Program VerticalPooSpec.AWS.Expense.model VerticalPooSpec.AWS.Expense.schema :=
      VerticalPooSpec.AWS.Expense.program) : Except String VerticalPooSpec.Transport.Manifest := do
  let rows ← cases.mapM fun (name, root, req, _) =>
    owner.case name root root req entities
  VerticalPooSpec.SchemaJson.manifest schema rows

end VerticalPooSpec.AWS.Expense.ValidatedExport
