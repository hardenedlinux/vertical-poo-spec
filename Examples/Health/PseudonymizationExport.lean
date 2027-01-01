import VerticalPooSpec.SchemaJson
import Examples.Health.Pseudonymization
import Examples.Health.Pseudonymization.Deployment
import Examples.Health.Pseudonymization.Lifecycle

/-! Export each composed root with the same source and target entities used by
the Lean decision proof. Rust Cedar validates the schema and replays the cases. -/

namespace VerticalPooSpec.PseudonymizationExport

open VerticalPooSpec.PseudonymizationExample

def manifest
    (owner : VerticalPooSpec.Functional.Program VerticalPooSpec.PseudonymizationExample.model VerticalPooSpec.PseudonymizationExample.schema :=
      VerticalPooSpec.PseudonymizationExample.program) : Except String VerticalPooSpec.Transport.Manifest := do
  unless hmacCatalogSeparated datasets do
    throw "cross-scope HMAC key reuse in published dataset catalog"
  let rows ← LeanPoo.Functional.Validation.traverse (fun (name, root, req, _) =>
    owner.case name root root req entities) cases
  VerticalPooSpec.SchemaJson.manifest schema rows

def deployableRoots : List PseudonymizationExample.Deployment.Root :=
  [.hospitalSiv, .randomizedGcm, .oneWayHmac,
   .resultRelease, .agentIncident, .recovered]

/-- Deployment artifacts have a typed allowlist; the migration ancestor is
    available only to the authorization regression manifest above. -/
def deploymentManifest
    (owner : VerticalPooSpec.Functional.Program VerticalPooSpec.PseudonymizationExample.model VerticalPooSpec.PseudonymizationExample.schema :=
      VerticalPooSpec.PseudonymizationExample.program) : Except String (List VerticalPooSpec.Transport.PolicyArtifact) := do
  unless hmacCatalogSeparated datasets do
    throw "cross-scope HMAC key reuse in published dataset catalog"
  let roots ← LeanPoo.Functional.Validation.traverse (fun root => do
    let publication ← (owner.publish root.name).mapError
      (fun _ => "deployable root failed Cedar publication")
    return { root := root.name, source := publication.snapshot }) deployableRoots
  return roots

end VerticalPooSpec.PseudonymizationExport
