import Examples.Health.Pseudonymization

/-!
Only an explicitly selected governed root can become a deployment artifact.
The unsafe migration ancestor remains available to negative authorization
fixtures but has no constructor in this publication contract.
-/

namespace VerticalPooSpec.PseudonymizationExample.Deployment

open VerticalPooSpec.PseudonymizationExample

inductive Root where
  | hospitalSiv
  | randomizedGcm
  | oneWayHmac
  | resultRelease
  | agentIncident
  | recovered
  deriving BEq, Repr

def Root.name : Root → String
  | .hospitalSiv => PseudonymizationExample.hospitalView.name
  | .randomizedGcm => PseudonymizationExample.randomizedView.name
  | .oneWayHmac => PseudonymizationExample.oneWayView.name
  | .resultRelease => PseudonymizationExample.resultRelease.name
  | .agentIncident => PseudonymizationExample.incident.name
  | .recovered => PseudonymizationExample.recovered.name

def publish
     (root : Root)
    (programContext : VerticalPooSpec.Functional.Program VerticalPooSpec.PseudonymizationExample.model VerticalPooSpec.PseudonymizationExample.schema :=
      VerticalPooSpec.PseudonymizationExample.program) :=
  programContext.publish root.name

end VerticalPooSpec.PseudonymizationExample.Deployment
