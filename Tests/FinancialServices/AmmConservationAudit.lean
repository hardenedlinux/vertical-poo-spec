import Productions.FinancialServices.AmmConservationFixture

/-!
Kernel Verification & Axiom Audit for Financial Services Dafny Hard-Cases #2:
Nonlinear Constant-Product AMM Rounding Drainage & Cross-Account Self-Transfer Aliasing.
-/

namespace VerticalPooSpec.Tests.FinancialServices.AmmConservationAudit

open VerticalPooSpec.Production.FinancialServices.AmmConservationFixture

#guard match buggyAmmRoundingProbe.run {} with | .refuted "rounding-dust-arbitrage" _ _ => true | _ => false
#guard match buggyAmmAliasingProbe.run {} with | .refuted "reentrancy-callback-bypass" _ _ => true | _ => false
#guard match hardenedAmmRoundingProbe.run {} with | .survived _ (_ :: _) => true | _ => false
#guard match hardenedAmmAliasingProbe.run {} with | .survived _ (_ :: _) => true | _ => false
#guard match hardenedAmmLivenessProbe.run {} with | .survived _ (_ :: _) => true | _ => false
#guard ammPipelineAuditOk == true

/-! ## Kernel Axiom Audit (`0 sorryAx`, `0 Lean.ofReduceBool`, `0 SMT`) -/

#print axioms buggy_amm_ceil_rounding_breaks_k
#print axioms hardened_amm_constant_product_unbounded
#print axioms hardenedAmmStep_preserves_invariant
#print axioms hardenedAmm_reachable_preserves_invariant
#print axioms ammTransferStatefulFailClosedLaw
#print axioms buggy_amm_rounding_arbitrage_disproved
#print axioms buggy_amm_self_transfer_inflation_disproved
#print axioms hardened_amm_liveness_certified
#print axioms buggy_amm_cti_disproved
#print axioms buggy_amm_assumption_collapse_disproved
#print axioms buggy_amm_mev_interleaving_disproved
#print axioms buggy_amm_migration_breakage_disproved
#print axioms buggy_amm_isomorphic_scale_disproved
#print axioms buggy_amm_mempool_nonInterference_disproved
#print axioms buggy_amm_host_replay_disproved
#print axioms buggy_amm_evolution_tamper_disproved

end VerticalPooSpec.Tests.FinancialServices.AmmConservationAudit
