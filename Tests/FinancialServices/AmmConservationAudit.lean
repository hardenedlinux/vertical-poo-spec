import LeanPoo.FFI.EvolutionExports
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

/-! ## Live Diamond-DAG Crossover, Certified Pareto Frontier & Evolution FFI -/

private def ammBranchGraph : LeanPoo.Evolution.EvolutionGraph :=
  let kd := "sha256:vps-amm-kernel-v1"
  let f0 : LeanPoo.Evolution.GenerationFloor :=
    { minDepth := 12, minExpanded := 512, minHeldOut := 2, requiredPrototypes := ["witness-replay"] }
  let nA : LeanPoo.Evolution.LineageNode :=
    { nodeId := "amm-depth", parentId? := some "gen-0", generation := 1, kernelDigest := kd
      floor := { minDepth := 20, minExpanded := 512, minHeldOut := 2
                 requiredPrototypes := ["witness-replay", "non-interference"] }
      archive := [{ defectId := "amm-dust-drain", kernelCertified := true, eliminatedAfter := true }] }
  let nB : LeanPoo.Evolution.LineageNode :=
    { nodeId := "amm-replay", parentId? := some "gen-0", generation := 1, kernelDigest := kd
      floor := { minDepth := 12, minExpanded := 2048, minHeldOut := 4
                 requiredPrototypes := ["witness-replay", "monotonic-evolution"] }
      archive := [{ defectId := "amm-self-alias", kernelCertified := true, eliminatedAfter := true }] }
  let eA : LeanPoo.Evolution.LineageEdge :=
    { fromId := "gen-0", toId := "amm-depth", rationale := "deepen AMM invariant"
      step := { generation := 1
                boundary := { kernelDigestBefore := kd, kernelDigestAfter := kd, sealedConstraintsPreserved := true }
                floorBefore := f0, floorAfter := nA.floor, priorArchive := [], newlyDiscovered := nA.archive } }
  let eB : LeanPoo.Evolution.LineageEdge :=
    { fromId := "gen-0", toId := "amm-replay", rationale := "broaden AMM replay"
      step := { generation := 1
                boundary := { kernelDigestBefore := kd, kernelDigestAfter := kd, sealedConstraintsPreserved := true }
                floorBefore := f0, floorAfter := nB.floor, priorArchive := [], newlyDiscovered := nB.archive } }
  match ammC4Graph.admitEdge nA eA with
  | .admitted g1 =>
      match g1.admitEdge nB eB with
      | .admitted g2 => g2
      | .rejected _ _ => g1
  | .rejected _ _ => ammC4Graph

#guard match ammBranchGraph.admitCrossoverEdge "amm-depth" "amm-replay" "amm-merge" "amm-xover"
    "recombine AMM depth + replay"
    { minDepth := 22, minExpanded := 2048, minHeldOut := 4
      requiredPrototypes := ["witness-replay", "non-interference", "monotonic-evolution"] }
    (Lean.Json.mkObj []) [{ defectId := "amm-join-certified", kernelCertified := true, eliminatedAfter := true }] 1 with
  | .admitted g' =>
      g'.allEdgesCertified &&
      (g'.certifiedParetoFrontier.map (·.nodeId)) == ["amm-merge"]
  | .rejected _ _ => false

#guard match Lean.Json.parse (LeanPoo.FFI.exportEvolutionVerifyGraph
    (Lean.Json.mkObj
      [ ("rootId", .str "gen-0"),
        ("nodes", .arr #[
          Lean.Json.mkObj [("nodeId", .str "gen-0"), ("kernelDigest", .str "sha256:vps-amm-kernel-v1"),
            ("floor", Lean.Json.mkObj [("minDepth", .num 12), ("minExpanded", .num 512), ("minHeldOut", .num 2),
              ("requiredPrototypes", .arr #[.str "witness-replay"])])]]),
        ("edges", .arr #[]) ]).compress) with
  | .ok j => (j.getObjValAs? (List String) "paretoFrontierIds").toOption == some ["gen-0"]
  | .error _ => false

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
