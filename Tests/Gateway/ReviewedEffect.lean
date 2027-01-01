import VerticalPooSpec.Gateway.ReviewedEffect
import Productions.Gateway.ReviewedEffects

open VerticalPooSpec.Gateway.ReviewedEffect
#print axioms invocation_installs_exact_successor
#print axioms invocation_then_current_effect
#print axioms actual_final_then_current_effect
#print axioms VerticalPooSpec.Transport.SchemaSource.wire_bound

-- Compiled model/root provenance is proof-bearing; an arbitrary alias is not.
#check_failure fun (source : VerticalPooSpec.Transport.PolicySource)
    (origin : VerticalPooSpec.Transport.PolicyOrigin source.policies) =>
  ({ origin with root := "unreviewed-root", compiled := rfl } :
    VerticalPooSpec.Transport.PolicyOrigin source.policies)
