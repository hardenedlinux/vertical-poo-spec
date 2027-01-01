import VerticalPooSpec.Functional.Capabilities
import VerticalPooSpec.PolicyJson
import VerticalPooSpec.SchemaJson
import Examples.Governance.AttestedDataAccess

/-! Recheck one compiled POO root against both versions of its entity schema. -/

namespace VerticalPooSpec.AttestedSchemaEvolutionExport

open VerticalPooSpec.AttestedDataAccessExample
open VerticalPooSpec.AttestedManifest

private def manifest
    (owner : VerticalPooSpec.Functional.Program VerticalPooSpec.AttestedDataAccessExample.model VerticalPooSpec.AttestedDataAccessExample.schema :=
      VerticalPooSpec.AttestedDataAccessExample.program) (candidate : Cedar.Validation.Schema) : Except String VerticalPooSpec.Transport.Manifest := do
  let mut rows : List VerticalPooSpec.Transport.Case := []
  for (name, req, _) in unchangedCases do
    let receipt ← owner.case
        name Root.strengthened.artifactRevision Root.strengthened.name req entities
    rows := rows ++ [receipt]
  let stale ← owner.case
      "stale-attestation" Root.strengthened.artifactRevision Root.strengthened.name (request customerDataset { attestationFresh := false }) entities
  VerticalPooSpec.SchemaJson.manifest candidate (rows ++ [stale])

def bundle
    (owner : VerticalPooSpec.Functional.Program VerticalPooSpec.AttestedDataAccessExample.model VerticalPooSpec.AttestedDataAccessExample.schema :=
      VerticalPooSpec.AttestedDataAccessExample.program) : Except String VerticalPooSpec.Transport.Entry := do
  return .evolution (← (manifest (owner := owner)) schema) (← (manifest (owner := owner)) schemaWithClassification)

end VerticalPooSpec.AttestedSchemaEvolutionExport
