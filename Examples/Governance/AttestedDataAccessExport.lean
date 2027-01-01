import Examples.Governance.AttestedDataAccess

/-! Export attested-data POO revisions and Lean-computed authorization receipts. -/

namespace VerticalPooSpec.AttestedDataAccessExport

open VerticalPooSpec.AttestedDataAccessExample
open VerticalPooSpec.AttestedManifest

private def case
    (owner : VerticalPooSpec.Functional.Program VerticalPooSpec.AttestedDataAccessExample.model VerticalPooSpec.AttestedDataAccessExample.schema :=
      VerticalPooSpec.AttestedDataAccessExample.program) (name : String) (root : Root) (req : Cedar.Spec.Request) :
    Except String VerticalPooSpec.Transport.Case :=
  owner.case name root.artifactRevision root.name req entities

def rows
    (owner : VerticalPooSpec.Functional.Program VerticalPooSpec.AttestedDataAccessExample.model VerticalPooSpec.AttestedDataAccessExample.schema :=
      VerticalPooSpec.AttestedDataAccessExample.program) : Except String (List VerticalPooSpec.Transport.Case) := do
  let stable ← LeanPoo.Functional.Validation.traverse (fun (name, req, _) => do
    let before ← (case (owner := owner)) s!"{name}-baseline" .baseline req
    let after ← (case (owner := owner)) s!"{name}-updated" .strengthened req
    return [before, after]) unchangedCases
  let staleBefore ← (case (owner := owner)) "stale-attestation-baseline" .baseline
    (request customerDataset { attestationFresh := false })
  let staleAfter ← (case (owner := owner)) "stale-attestation-updated" .strengthened
    (request customerDataset { attestationFresh := false })
  let inherited ← (case (owner := owner)) "pre-integration-broad-permit" .ownerOnly
    (request financeDataset {})
  return stable.flatten ++ [staleBefore, staleAfter, inherited]

def manifest
    (owner : VerticalPooSpec.Functional.Program VerticalPooSpec.AttestedDataAccessExample.model VerticalPooSpec.AttestedDataAccessExample.schema :=
      VerticalPooSpec.AttestedDataAccessExample.program) : Except String VerticalPooSpec.Transport.Manifest := do
  return { cases := (← (rows (owner := owner))) }

end VerticalPooSpec.AttestedDataAccessExport
