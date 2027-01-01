import VerticalPooSpec.Functional.Reuse
import Examples.Cloud.DataProtection.GoogleSdpRelease

namespace VerticalPooSpec.Cloud.DataProtection.GoogleSdpRelease

open VerticalPooSpec.Cloud.Pipeline

def manifest
    (owner : VerticalPooSpec.Functional.Program VerticalPooSpec.Cloud.DataProtection.GoogleSdpRelease.model VerticalPooSpec.Cloud.DataProtection.GoogleSdpRelease.schema :=
      VerticalPooSpec.Cloud.DataProtection.GoogleSdpRelease.program) : Except String VerticalPooSpec.Transport.Manifest := do
  let source := owner
  let inputs : List VerticalPooSpec.Functional.AuthorizationInput := choices.flatMap fun choice =>
    [⟨s!"{choice.name}-pipeline", choice.root, choice.root,
      GoogleThreatCase.request GoogleThreatCase.candidate choice.pipeline, entities⟩,
     ⟨s!"{choice.name}-transform", choice.root, choice.root, transformRequest choice, entities⟩]
  let rows ← source.cases inputs
  return { cases := rows }

end VerticalPooSpec.Cloud.DataProtection.GoogleSdpRelease
