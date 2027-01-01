import VerticalPooSpec.Functional.Capabilities
import Examples.Enterprise.Agent.Chain.AgentChain

namespace VerticalPooSpec.AgentChainExport

open VerticalPooSpec.AgentChainExample

def manifest
    (owner : VerticalPooSpec.Functional.Program VerticalPooSpec.AgentChainExample.chainModel VerticalPooSpec.AgentDelegationExample.schema :=
      VerticalPooSpec.AgentChainExample.chainProgram) : Except String VerticalPooSpec.Transport.Manifest := do
  let mut rows : List VerticalPooSpec.Transport.Case := []
  for (name, delegationRoot, originRoot, path, origin, _) in cases do
    if validPath path then
      for ((root, req), index) in (checks delegationRoot originRoot path origin).zipIdx do
        let receipt ← owner.case
            s!"{name}-layer-{index}" root.toLower root req chainEntities
        rows := rows ++ [receipt]
  return { cases := rows }

end VerticalPooSpec.AgentChainExport
