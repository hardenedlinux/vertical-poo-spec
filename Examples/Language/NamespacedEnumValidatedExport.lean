import VerticalPooSpec.Functional.Capabilities
import VerticalPooSpec.SchemaJson
import Examples.Language.NamespacedEnum

namespace VerticalPooSpec.NamespacedEnumValidatedExport

open VerticalPooSpec.NamespacedEnumExample

def manifest
    (owner : VerticalPooSpec.Functional.Program VerticalPooSpec.NamespacedEnumExample.model VerticalPooSpec.NamespacedEnumExample.schema :=
      VerticalPooSpec.NamespacedEnumExample.program) : Except String VerticalPooSpec.Transport.Manifest := do
  let rows ← cases.mapM fun (name, root, req, _) =>
    owner.case name root.toLower root req entities
  VerticalPooSpec.SchemaJson.manifest schema rows

end VerticalPooSpec.NamespacedEnumValidatedExport
