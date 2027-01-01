import VerticalPooSpec.Functional.Capabilities
import Examples.Language.ScopeAndPattern

namespace VerticalPooSpec.ScopeAndPatternExport

open VerticalPooSpec.ScopeAndPatternExample

def manifest
    (owner : VerticalPooSpec.Functional.Program VerticalPooSpec.ScopeAndPatternExample.model VerticalPooSpec.ScopeAndPatternExample.schema :=
      VerticalPooSpec.ScopeAndPatternExample.program) : Except String VerticalPooSpec.Transport.Manifest := do
  let exported ← cases.mapM fun (name, root, req, _) =>
    owner.case name root.toLower root req entities
  return { cases := exported }

end VerticalPooSpec.ScopeAndPatternExport
