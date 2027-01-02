import LeanPoo.FFI.EvolutionExports
import Productions.FinancialServices.AmmConservationFixture
import Tests.FinancialServices.EvolutionVariantKit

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

#guard
  let kd := "sha256:vps-amm-kernel-v1"
  let chainOk := LeanPoo.Evolution.evaluateOverlayChainTransition ammC4BaseCfg
    [ Lean.Json.mkObj [("maxDepth", .num 16), ("prototypes+", .arr #[.str "non-interference"])],
      Lean.Json.mkObj [("maxExpanded", .num 1024), ("minHeldOut", .num 4), ("prototypes+", .arr #[.str "monotonic-evolution"])] ]
    kd 1 [] [{ defectId := "amm-chain-1", kernelCertified := true, eliminatedAfter := true }] 0
  let chainTamper := LeanPoo.Evolution.evaluateOverlayChainTransition ammC4BaseCfg
    [ Lean.Json.mkObj [("maxDepth", .num 2)], Lean.Json.mkObj [("maxDepth", .num 24)] ] kd 1 [] [] 0
  let cfgA := Lean.Json.mkObj
    [ ("$sealed", .arr #[.str "kernelDigest"]), ("$appendOnly", .arr #[.str "prototypes"]),
      ("$min", Lean.Json.mkObj [("maxDepth", .num 20), ("maxExpanded", .num 512), ("minHeldOut", .num 2)]),
      ("kernelDigest", .str kd), ("maxDepth", .num 20), ("maxExpanded", .num 512),
      ("minHeldOut", .num 2), ("prototypes", .arr #[.str "witness-replay", .str "non-interference"]) ]
  let cfgB := Lean.Json.mkObj
    [ ("$sealed", .arr #[.str "kernelDigest", .str "auditPolicy"]), ("$appendOnly", .arr #[.str "prototypes"]),
      ("$min", Lean.Json.mkObj [("maxDepth", .num 12), ("maxExpanded", .num 2048), ("minHeldOut", .num 4)]),
      ("kernelDigest", .str kd), ("auditPolicy", .str "strict"), ("maxDepth", .num 12),
      ("maxExpanded", .num 2048), ("minHeldOut", .num 4),
      ("prototypes", .arr #[.str "witness-replay", .str "monotonic-evolution"]) ]
  let badXover := match ammBranchGraph.admitOverlayCrossoverEdge "amm-depth" "amm-replay" "amm-bad" "amm-bad-xover"
      "tamper parent B sealed policy" cfgA cfgB
      (Lean.Json.mkObj [("auditPolicy", .str "relaxed"), ("maxDepth", .num 22), ("maxExpanded", .num 2048), ("minHeldOut", .num 4)]) [] 0 with
    | .rejected .kernelTampered _ => true
    | _ => false
  let okXover := match ammBranchGraph.admitOverlayCrossoverEdge "amm-depth" "amm-replay" "amm-merge" "amm-xover"
      "recombine AMM depth + replay under dual C4 contracts" cfgA cfgB
      (Lean.Json.mkObj [("maxDepth", .num 22), ("maxExpanded", .num 2048), ("minHeldOut", .num 4),
        ("prototypes+", .arr #[.str "monotonic-evolution"])])
      [{ defectId := "amm-join-certified", kernelCertified := true, eliminatedAfter := true }] 1 with
    | .admitted g' =>
        g'.allEdgesCertified &&
        (g'.certifiedParetoFrontier.map (·.nodeId)) == ["amm-merge"] &&
        (match Lean.Json.parse (LeanPoo.FFI.exportEvolutionVerifyGraph g'.toJson.compress) with
         | .ok j =>
             (j.getObjValAs? Bool "allEdgesCertified").toOption == some true &&
             (j.getObjValAs? Nat "nodeCount").toOption == some 4 &&
             (j.getObjValAs? Nat "edgeCount").toOption == some 4 &&
             (j.getObjValAs? (List String) "paretoFrontierIds").toOption == some ["amm-merge"]
         | .error _ => false)
    | .rejected _ _ => false
  chainOk.verdict == .improved && chainTamper.verdict == .kernelTampered && badXover && okXover

#guard
  let kd := "sha256:vps-amm-kernel-v1"
  match LeanPoo.Evolution.registerPrototypeE LeanPoo.Evolution.PrototypeRegistry.empty
      "amm-base" ammC4BaseCfg true with
  | .error _ => false
  | .ok reg0 =>
      let sealedFail := !(LeanPoo.Evolution.registerPrototypeE reg0 "amm-base"
        (Lean.Json.mkObj [("maxDepth", .num 99)]) false).isOk
      let mixinA := Lean.Json.mkObj
        [ ("extends", .str "amm-base"), ("maxDepth", .num 16), ("prototypes+", .arr #[.str "non-interference"]) ]
      let mixinB := Lean.Json.mkObj
        [ ("extends", .str "amm-base"), ("maxExpanded", .num 1024), ("minHeldOut", .num 4),
          ("prototypes+", .arr #[.str "monotonic-evolution"]) ]
      match LeanPoo.Evolution.registerPrototypeE reg0 "amm-mixin-a" mixinA false with
      | .error _ => false
      | .ok reg1 =>
          match LeanPoo.Evolution.registerPrototypeE reg1 "amm-mixin-b" mixinB false with
          | .error _ => false
          | .ok reg2 =>
              let rogueBypass :=
                (LeanPoo.Evolution.evaluateRegistryOverlayTransition reg2 "amm-base" "amm-rogue"
                  (Lean.Json.mkObj [("maxDepth", .num 32), ("maxExpanded", .num 2048), ("minHeldOut", .num 6),
                    ("prototypes", .arr #[.str "witness-replay", .str "rogue"])])
                  (Lean.Json.mkObj []) false kd 1 []
                  [{ defectId := "amm-rogue", kernelCertified := true, eliminatedAfter := true }]).verdict == .kernelTampered
              let diamondDef := Lean.Json.mkObj
                [ ("extends", .arr #[.str "amm-mixin-a", .str "amm-mixin-b"]),
                  ("maxDepth", .num 20), ("maxExpanded", .num 2048), ("minHeldOut", .num 5),
                  ("prototypes+", .arr #[.str "amm-diamond-audit"]) ]
              let admitOk := match ammC4Graph.admitRegistryExtensionEdge reg2 "gen-0" "amm-reg-diamond"
                  "amm-reg-trace" "dynamic diamond AMM prototype" "amm-base" "amm-diamond"
                  diamondDef (Lean.Json.mkObj [("maxDepth", .num 24)]) true
                  [{ defectId := "amm-reg-certified", kernelCertified := true, eliminatedAfter := true }] 0 with
                | (.admitted g', some reg') =>
                    g'.allEdgesCertified && reg'.isSealed "amm-diamond" &&
                    (let req := Lean.Json.mkObj
                      [ ("graph", ammC4Graph.toJson), ("registry", reg2.toJson),
                        ("parentId", .str "gen-0"), ("childId", .str "amm-ffi-diamond"),
                        ("reasoningTraceId", .str "amm-ffi-trace"), ("rationale", .str "ffi registry admission"),
                        ("basePrototype", .str "amm-base"), ("candidatePrototype", .str "amm-ffi-proto"),
                        ("candidateDefinition", diamondDef), ("sealCandidate", .bool true),
                        ("newlyDiscovered", .arr #[Lean.Json.mkObj [("defectId", .str "amm-ffi-w"),
                          ("kernelCertified", .bool true), ("eliminatedAfter", .bool true)]]) ]
                     ((LeanPoo.FFI.exportEvolutionAdmitRegistryEdge req.compress).splitOn "\"admitted\":true").length > 1)
                | _ => false
              sealedFail && rogueBypass && admitOk

#guard VerticalPooSpec.Tests.FinancialServices.EvolutionVariantKit.verifyFinancialVariantAlgebra
    "amm" ammC4BaseCfg ammBranchGraph "amm-depth" "amm-replay"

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
