/-
  SPDX-FileCopyrightText: 2026 hardenedlinux Linux Team and Contributors
  SPDX-License-Identifier: LGPL-2.1-or-later

  Kernel Audit Test Suite for Financial Services Dafny Hard-Cases Suite #3
  (Collateralized Lending Liquidation, Interest-Accrual Precision, Multi-Step
  Auto-Seeding & `"overlay-backward"` Threat Catalogs).
-/

import Productions.FinancialServices.LendingLiquidationFixture

namespace VerticalPooSpec.Tests.FinancialServices.LendingLiquidationAudit

open VerticalPooSpec.Production.FinancialServices.LendingLiquidationFixture

#guard lendingPipelineAuditOk == true
#guard buggyLendingAutoSeeds.length > 1
#guard hardenedLendingAutoSeeds.length > 1

#guard match buggyLendingRoundingProbe.run {} with
  | .refuted "rounding-dust-arbitrage" _ _ => true
  | _ => false

#guard match buggyLendingLiskovProbe.run {} with
  | .refuted "reentrancy-callback-bypass" _ _ => true
  | _ => false

#guard match buggyLendingOverlayBackwardProbe.runWithPolicy lendingOverlayPolicy {} with
  | .refuted _ => true
  | _ => false

#guard match hardenedLendingOverlayBackwardProbe.runWithPolicy lendingOverlayPolicy {} with
  | .exhausted _ => true
  | _ => false

#print axioms buggy_lending_split_borrow_zero_interest
#print axioms hardened_interest_subadditive_unbounded
#print axioms hardenedLendingStep_preserves_invariant
#print axioms hardenedLending_reachable_preserves_invariant
#print axioms buggy_lending_interest_dust_disproved
#print axioms buggy_lending_liskov_liquidation_disproved
#print axioms hardened_lending_liveness_certified
#print axioms buggy_lending_overlay_catalog_disproved
#print axioms weak_lending_inv_cti_disproved
#print axioms buggy_lending_assumption_collapse_disproved
#print axioms buggy_lending_interleaving_disproved
#print axioms buggy_lending_migration_breakage_disproved
#print axioms buggy_lending_isomorphic_scale_disproved
#print axioms buggy_lending_cross_borrower_nonInterference_disproved
#print axioms buggy_lending_host_replay_disproved
#print axioms buggy_lending_evolution_weakening_disproved

end VerticalPooSpec.Tests.FinancialServices.LendingLiquidationAudit
