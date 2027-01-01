import Examples.Health.PriorAuthorization.InternalChannels

namespace VerticalPooSpec.PriorAuthorizationInternalChannelsExport

open VerticalPooSpec.PriorAuthorizationInternalChannels

def manifest
    (owner : VerticalPooSpec.Functional.Program VerticalPooSpec.PriorAuthorizationInternalChannels.model VerticalPooSpec.PriorAuthorizationInternalChannels.schema :=
      VerticalPooSpec.PriorAuthorizationInternalChannels.program) : Except String VerticalPooSpec.Transport.Manifest := do
  let rows ← LeanPoo.Functional.Validation.traverse (fun (name, root, envelope, _) =>
    owner.case name root root (request envelope) entities) cases
  VerticalPooSpec.SchemaJson.manifest schema rows

end VerticalPooSpec.PriorAuthorizationInternalChannelsExport
