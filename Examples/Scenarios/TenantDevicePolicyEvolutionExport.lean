import VerticalPooSpec.Functional.Capabilities
import Examples.Scenarios.TenantDevicePolicyEvolution
import VerticalPooSpec.PolicyJson

/-! Export every POO revision and named tenant/device decision to Cedar Rust. -/

namespace VerticalPooSpec.TenantDevicePolicyEvolutionExport

open VerticalPooSpec.TenantDeviceAuthorizationExample

def manifest
    (owner : VerticalPooSpec.Functional.Program VerticalPooSpec.TenantDeviceAuthorizationExample.model VerticalPooSpec.TenantDeviceAuthorizationExample.schema :=
      VerticalPooSpec.TenantDeviceAuthorizationExample.program) : Except String VerticalPooSpec.Transport.Manifest := do
  let rows ← expectedDecisions.zipIdx.mapM fun ((root, req, _), index) =>
    owner.case
        s!"{root.toLower}-case-{index}" root.toLower root req entities
  return { cases := rows }

end VerticalPooSpec.TenantDevicePolicyEvolutionExport
