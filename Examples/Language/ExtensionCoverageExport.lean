import VerticalPooSpec.Functional.Capabilities
import Examples.Language.ExtensionCoverage

namespace VerticalPooSpec.ExtensionCoverageExport

open VerticalPooSpec.ExtensionCoverageExample

def manifest
    (owner : VerticalPooSpec.Functional.Compilation VerticalPooSpec.ExtensionCoverageExample.model :=
      VerticalPooSpec.ExtensionCoverageExample.program) : Except String VerticalPooSpec.Transport.Manifest := do
  let exported ← cases.mapM fun (name, root, req, _) =>
    owner.case name root.toLower root req entities
  return { cases := exported }

end VerticalPooSpec.ExtensionCoverageExport
