import VerticalPooSpec.Functional.Reuse
import Examples.Cloud.Pipeline.DeploymentCase

namespace VerticalPooSpec.Cloud.Pipeline.DeploymentCase

def manifest
    (owner : VerticalPooSpec.Functional.Program VerticalPooSpec.Cloud.Pipeline.DeploymentCase.model VerticalPooSpec.Cloud.Pipeline.DeploymentCase.schema :=
      VerticalPooSpec.Cloud.Pipeline.DeploymentCase.program) : Except String VerticalPooSpec.Transport.Manifest := do
  let source := owner
  let inputs : List VerticalPooSpec.Functional.AuthorizationInput := choices.flatMap fun choice =>
    [⟨s!"{choice.name}-promotion", choice.root, choice.root,
      GoogleThreatCase.request GoogleThreatCase.candidate choice.pipeline, entities⟩,
     ⟨s!"{choice.name}-deployment", choice.root, choice.root, deployRequest choice, entities⟩]
  let rows ← source.cases inputs
  return { cases := rows }

end VerticalPooSpec.Cloud.Pipeline.DeploymentCase
