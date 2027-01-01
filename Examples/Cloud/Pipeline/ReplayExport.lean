import Examples.Cloud.Pipeline.GoogleThreatCase

/-! Export the same stage decisions checked in Lean for Cedar Rust replay. -/

namespace VerticalPooSpec.Cloud.Pipeline.GoogleThreatCase

def manifest
    (owner : VerticalPooSpec.Functional.Program VerticalPooSpec.Cloud.Pipeline.GoogleThreatCase.model VerticalPooSpec.Cloud.Pipeline.GoogleThreatCase.schema :=
      VerticalPooSpec.Cloud.Pipeline.GoogleThreatCase.program) : Except String VerticalPooSpec.Transport.Manifest := do
  let rows ← LeanPoo.Functional.Validation.traverse (fun (name, root, resource, facts, _) =>
    owner.case name root root
      (request resource facts) entities) cases
  return { cases := rows }

end VerticalPooSpec.Cloud.Pipeline.GoogleThreatCase
