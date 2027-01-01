import VerticalPooSpec.Functional.Capabilities
import Examples.Enterprise.Agent.Delegation.AgentDelegation

namespace VerticalPooSpec.AgentDelegationExport

open VerticalPooSpec.AgentDelegationExample

def manifest
    (owner : VerticalPooSpec.Functional.Program VerticalPooSpec.AgentDelegationExample.model VerticalPooSpec.AgentDelegationExample.schema :=
      VerticalPooSpec.AgentDelegationExample.program) : Except String VerticalPooSpec.Transport.Manifest := do
  let mut rows : List VerticalPooSpec.Transport.Case := []
  for (name, roots, agent, tool, origin, depth, capability, _) in flowCases do
    for ((root, req), index) in (checks roots agent tool origin depth capability).zipIdx do
      let receipt ← owner.case
          s!"{name}-layer-{index}" root.toLower root req entities
      rows := rows ++ [receipt]
  for ((root, req), index) in malformedChecks.zipIdx do
    let receipt ← owner.case
        s!"malformed-origin-layer-{index}" root.toLower root req entities
    rows := rows ++ [receipt]
  return { cases := rows }

end VerticalPooSpec.AgentDelegationExport
