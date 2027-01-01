import Examples.Enterprise.Payment.PaymentRelease

namespace VerticalPooSpec.PaymentReleaseExport

open VerticalPooSpec.PaymentReleaseExample

def manifest
    (owner : VerticalPooSpec.Functional.Program VerticalPooSpec.PaymentReleaseExample.model VerticalPooSpec.PaymentReleaseExample.schema :=
      VerticalPooSpec.PaymentReleaseExample.program) : Except String VerticalPooSpec.Transport.Manifest := do
  let operations ← LeanPoo.Functional.Validation.traverse
    (fun (name, root, preparer, releaser, resource, _) =>
      LeanPoo.Functional.Validation.traverse
        (fun (label, input) => owner.case label root.toLower root input entities)
        [(s!"{name}-prepare", request preparer prepare resource),
         (s!"{name}-release", request releaser release resource)]) operationCases
  let branches ← LeanPoo.Functional.Validation.traverse
    (fun (name, root, principal, action, resource, _) =>
      owner.case name root.toLower root (request principal action resource) entities)
    branchCases
  let rows := operations.flatten ++ branches
  return { cases := rows }

end VerticalPooSpec.PaymentReleaseExport
