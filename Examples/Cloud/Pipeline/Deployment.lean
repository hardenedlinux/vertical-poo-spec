import VerticalPooSpec.Functional.Capabilities
import Examples.Cloud.Pipeline.GoogleThreatCase

/-! Only complete pipeline roots can be selected for publication. Stage roots
remain observable for regression cases but are not deployment choices. -/

namespace VerticalPooSpec.Cloud.Pipeline.GoogleThreatCase.Deployment

open VerticalPooSpec.Cloud.Pipeline.GoogleThreatCase

inductive Root where
  | releaseReady
  | quarantined
  | recovered
  deriving DecidableEq, Repr

def Root.name : Root → String
  | .releaseReady => "ReleaseReady"
  | .quarantined => "Quarantined"
  | .recovered => "Recovered"

def publish
     (root : Root)
    (programContext : VerticalPooSpec.Functional.Program VerticalPooSpec.Cloud.Pipeline.GoogleThreatCase.model VerticalPooSpec.Cloud.Pipeline.GoogleThreatCase.schema :=
      VerticalPooSpec.Cloud.Pipeline.GoogleThreatCase.program) :=
  programContext.publish root.name

end VerticalPooSpec.Cloud.Pipeline.GoogleThreatCase.Deployment
