import VerticalPooSpec.Functional.Capabilities
import Examples.Enterprise.Agent.Payment.AgentPayment

namespace VerticalPooSpec.AgentPaymentExport

open VerticalPooSpec.AgentPaymentExample

def manifest
    (owner : VerticalPooSpec.Functional.Program VerticalPooSpec.AgentPaymentExample.paymentModel VerticalPooSpec.AgentPaymentExample.paymentSchema :=
      VerticalPooSpec.AgentPaymentExample.paymentProgram) : Except String VerticalPooSpec.Transport.Manifest := do
  let mut rows : List VerticalPooSpec.Transport.Case := []
  for (name, root, account, origin, requested, _) in cases do
    for ((layerRoot, req), index) in (checks root account origin requested).zipIdx do
      let receipt ← owner.case
          s!"{name}-layer-{index}" layerRoot.toLower layerRoot req paymentEntities
      rows := rows ++ [receipt]
  for ((root, req), index) in malformedChecks.zipIdx do
    let receipt ← owner.case
        s!"malformed-origin-layer-{index}" root.toLower root req paymentEntities
    rows := rows ++ [receipt]
  return { cases := rows }

end VerticalPooSpec.AgentPaymentExport
