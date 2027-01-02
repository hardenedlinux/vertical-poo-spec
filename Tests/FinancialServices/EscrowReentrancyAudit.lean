import Productions.FinancialServices.EscrowReentrancyFixture

/-!
Kernel Verification & Axiom Audit for the Financial Services Dafny Hard-Cases
Escrow Reentrancy, Split-Smurfing, Nonlinear Fee-Dust & Liveness Suite.
-/

namespace VerticalPooSpec.Tests.FinancialServices.EscrowReentrancyAudit

open VerticalPooSpec.Production.FinancialServices.EscrowReentrancyFixture

#guard match buggyEscrowSplitProbe.run {} with | .refuted "split-order-bypass" _ _ => true | _ => false
#guard match buggyEscrowReentrancyProbe.run {} with | .refuted "reentrancy-double-release" _ _ => true | _ => false
#guard match buggyEscrowFeeDustProbe.run {} with | .refuted "fee-dust-underpayment" _ _ => true | _ => false
#guard match overConstrainedEscrowLivenessProbe.run {} with | .livenessBroken "legitimate-escrow-settled" _ _ => true | _ => false
#guard match hardenedEscrowSplitProbe.run {} with | .survived _ (_ :: _) => true | _ => false
#guard match hardenedEscrowReentrancyProbe.run {} with | .survived _ (_ :: _) => true | _ => false
#guard match hardenedEscrowFeeDustProbe.run {} with | .survived _ (_ :: _) => true | _ => false
#guard match hardenedEscrowLivenessProbe.run {} with | .survived _ (_ :: _) => true | _ => false
#guard escrowPipelineAuditOk == true

/-! ## Kernel Axiom Audit (`0 sorryAx`, `0 Lean.ofReduceBool`, `0 SMT`) -/

#print axioms buggy_floor_fee_dust_arbitrage_refuted
#print axioms hardened_ceil_fee_subadditive_unbounded
#print axioms hardenedEscrowStep_preserves_invariant
#print axioms hardenedEscrow_reachable_preserves_invariant
#print axioms escrowStatefulFailClosedLaw
#print axioms buggy_escrow_split_smurfing_disproved
#print axioms buggy_escrow_reentrancy_disproved
#print axioms buggy_escrow_fee_dust_disproved
#print axioms hardened_escrow_liveness_certified

end VerticalPooSpec.Tests.FinancialServices.EscrowReentrancyAudit
