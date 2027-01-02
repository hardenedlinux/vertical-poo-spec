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

/-! ## Live C4 Overlay-Bridge & Open JSON Hydration Guards -/

private def ammC4BaseCfg : Lean.Json :=
  Lean.Json.mkObj
    [ ("$sealed", .arr #[.str "roundingMode"]),
      ("$appendOnly", .arr #[.str "prototypes"]),
      ("$min", Lean.Json.mkObj [("maxDepth", .num 12), ("maxExpanded", .num 512)]),
      ("roundingMode", .str "ceil-in-favor-of-pool"),
      ("maxDepth", .num 12),
      ("maxExpanded", .num 512),
      ("minHeldOut", .num 2),
      ("prototypes", .arr #[.str "witness-replay"]) ]

#guard (LeanPoo.Evolution.evaluateOverlayTransition ammC4BaseCfg
  (Lean.Json.mkObj [("maxDepth", .num 20), ("maxExpanded", .num 2048),
    ("minHeldOut", .num 3), ("prototypes+", .arr #[.str "monotonic-evolution"])])
  "sha256:vps-amm-kernel-v1" 1 []).verdict == .improved

private def ammC4Graph : LeanPoo.Evolution.EvolutionGraph :=
  { rootId := "gen-0"
    nodes :=
      [ { nodeId := "gen-0"
          kernelDigest := "sha256:vps-amm-kernel-v1"
          floor := { minDepth := 12, minExpanded := 512, minHeldOut := 2, requiredPrototypes := ["witness-replay"] } } ]
    edges := [] }

#guard match ammC4Graph.admitOverlayEdge
    "gen-0" "gen-1" "amm-trace" "sealed-rounding-override" ammC4BaseCfg
    (Lean.Json.mkObj [("roundingMode", .str "floor")]) with
  | .rejected .kernelTampered _ => true
  | _ => false

#guard match LeanPoo.Evolution.decodeEvolutionProbesFieldE
    (.arr #[Lean.Json.mkObj
      [ ("label", .str "amm-c4-hydrated"), ("kernelDigest", .str "sha256:vps-amm-kernel-v1"),
        ("baseConfig", ammC4BaseCfg),
        ("overlayPatch", Lean.Json.mkObj [("roundingMode", .str "floor")]) ]]) with
  | .ok [p] => p.verdict == .kernelTampered
  | _ => false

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
