import VerticalPooSpec.Functional.Capabilities
import Examples.Enterprise.Vehicle.Uptane.SupplierTransition

/-! Export the same policy revisions and per-layer requests checked in Lean. -/

namespace VerticalPooSpec.SupplierTransitionExport

open VerticalPooSpec.SupplierTransitionExample

def manifest
    (owner : VerticalPooSpec.Functional.Program VerticalPooSpec.SupplierTransitionExample.model VerticalPooSpec.SupplierTransitionExample.schema :=
      VerticalPooSpec.SupplierTransitionExample.program) : Except String VerticalPooSpec.Transport.Manifest := do
  let mut rows : List VerticalPooSpec.Transport.Case := []
  for (name, root, supplier, target, facts, _, _) in updateCases do
    for ((layerRoot, request), index) in (updateChecks root supplier target facts).zipIdx do
      let receipt ← owner.case
          s!"{name}-layer-{index}" layerRoot.toLower layerRoot request entities
      rows := rows ++ [receipt]
  for (name, root, target, facts, _) in manifestCases do
    let receipt ← owner.case
        name root.toLower root (manifestRequest target facts) entities
    rows := rows ++ [receipt]
  return { cases := rows }

end VerticalPooSpec.SupplierTransitionExport
