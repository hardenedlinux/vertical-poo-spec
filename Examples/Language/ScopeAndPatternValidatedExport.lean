import VerticalPooSpec.SchemaJson
import Examples.Language.ScopeAndPatternExport

namespace VerticalPooSpec.ScopeAndPatternValidatedExport

def manifest
    (owner : VerticalPooSpec.Functional.Program VerticalPooSpec.ScopeAndPatternExample.model VerticalPooSpec.ScopeAndPatternExample.schema :=
      VerticalPooSpec.ScopeAndPatternExample.program) : Except String VerticalPooSpec.Transport.Manifest := do
  let rows ← (VerticalPooSpec.ScopeAndPatternExport.manifest (owner := owner))
  let cases := rows.cases
  VerticalPooSpec.SchemaJson.manifest
    VerticalPooSpec.ScopeAndPatternExample.schema cases

end VerticalPooSpec.ScopeAndPatternValidatedExport
