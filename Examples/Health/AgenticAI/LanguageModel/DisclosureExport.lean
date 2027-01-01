import VerticalPooSpec.SchemaJson
import Examples.Health.AgenticAI.LanguageModel.Disclosure

/-! The same synthetic requests and composed policy roots are replayed by
the official Cedar Rust validator and authorizer. -/

namespace VerticalPooSpec.AgenticAI.LanguageModel.DisclosureExport

open VerticalPooSpec.AgenticAI.LanguageModel.Disclosure

def manifest
    (owner : VerticalPooSpec.Functional.Program VerticalPooSpec.AgenticAI.LanguageModel.Disclosure.publicationModel VerticalPooSpec.AgenticAI.LanguageModel.Disclosure.publicationSchema :=
      VerticalPooSpec.AgenticAI.LanguageModel.Disclosure.program) : Except String VerticalPooSpec.Transport.Manifest := do
  let rows ← LeanPoo.Functional.Validation.traverse (fun (name, root, state, effect, _) =>
    owner.case name root
      root (projectedRequest state effect) publicationEntities) Disclosure.cases
  VerticalPooSpec.SchemaJson.manifest publicationSchema rows

end VerticalPooSpec.AgenticAI.LanguageModel.DisclosureExport
