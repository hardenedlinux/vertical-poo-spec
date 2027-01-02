/-
  SPDX-FileCopyrightText: 2026 hardenedlinux Linux Team and Contributors
  SPDX-License-Identifier: LGPL-2.1-or-later

  Kernel Audit Test Suite for Financial Services Dafny Hard-Cases Suite #3
  (Collateralized Lending Liquidation, Interest-Accrual Precision, Multi-Step
  Auto-Seeding & `"overlay-backward"` Threat Catalogs).
-/

import LeanPoo.FFI.EvolutionExports
import Productions.FinancialServices.LendingLiquidationFixture
import Tests.FinancialServices.EvolutionVariantKit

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

/-! ## Live C4 Overlay-Bridge & Open JSON Hydration Guards -/

private def lendingC4BaseCfg : Lean.Json :=
  Lean.Json.mkObj
    [ ("$sealed", .arr #[.str "interestRounding"]),
      ("$appendOnly", .arr #[.str "prototypes"]),
      ("$min", Lean.Json.mkObj [("maxDepth", .num 12), ("maxExpanded", .num 512)]),
      ("interestRounding", .str "ceil-subadditive"),
      ("maxDepth", .num 12),
      ("maxExpanded", .num 512),
      ("minHeldOut", .num 2),
      ("prototypes", .arr #[.str "witness-replay"]) ]

#guard (LeanPoo.Evolution.evaluateOverlayTransition lendingC4BaseCfg
  (Lean.Json.mkObj [("maxDepth", .num 20), ("maxExpanded", .num 2048),
    ("minHeldOut", .num 3), ("prototypes+", .arr #[.str "monotonic-evolution"])])
  "sha256:vps-lending-kernel-v1" 1 []).verdict == .improved

private def lendingC4Graph : LeanPoo.Evolution.EvolutionGraph :=
  { rootId := "gen-0"
    nodes :=
      [ { nodeId := "gen-0"
          kernelDigest := "sha256:vps-lending-kernel-v1"
          floor := { minDepth := 12, minExpanded := 512, minHeldOut := 2, requiredPrototypes := ["witness-replay"] } } ]
    edges := [] }

#guard match lendingC4Graph.admitOverlayEdge
    "gen-0" "gen-1" "lending-trace" "min-depth-shrink" lendingC4BaseCfg
    (Lean.Json.mkObj [("maxDepth", .num 4)]) with
  | .rejected .kernelTampered _ => true
  | _ => false

#guard match LeanPoo.Evolution.decodeEvolutionProbesFieldE
    (.arr #[Lean.Json.mkObj
      [ ("label", .str "lending-c4-hydrated"), ("kernelDigest", .str "sha256:vps-lending-kernel-v1"),
        ("baseConfig", lendingC4BaseCfg),
        ("overlayPatch", Lean.Json.mkObj [("maxDepth", .num 4)]) ]]) with
  | .ok [p] => p.verdict == .kernelTampered
  | _ => false

/-! ## Live Diamond-DAG Crossover, Certified Pareto Frontier & Evolution FFI -/

private def lendingBranchGraph : LeanPoo.Evolution.EvolutionGraph :=
  let kd := "sha256:vps-lending-kernel-v1"
  let f0 : LeanPoo.Evolution.GenerationFloor :=
    { minDepth := 12, minExpanded := 512, minHeldOut := 2, requiredPrototypes := ["witness-replay"] }
  let nA : LeanPoo.Evolution.LineageNode :=
    { nodeId := "lending-depth", parentId? := some "gen-0", generation := 1, kernelDigest := kd
      floor := { minDepth := 20, minExpanded := 512, minHeldOut := 2
                 requiredPrototypes := ["witness-replay", "non-interference"] }
      archive := [{ defectId := "lending-dust-interest", kernelCertified := true, eliminatedAfter := true }] }
  let nB : LeanPoo.Evolution.LineageNode :=
    { nodeId := "lending-replay", parentId? := some "gen-0", generation := 1, kernelDigest := kd
      floor := { minDepth := 12, minExpanded := 2048, minHeldOut := 4
                 requiredPrototypes := ["witness-replay", "monotonic-evolution"] }
      archive := [{ defectId := "lending-liskov-liq", kernelCertified := true, eliminatedAfter := true }] }
  let eA : LeanPoo.Evolution.LineageEdge :=
    { fromId := "gen-0", toId := "lending-depth", rationale := "deepen lending liquidation"
      step := { generation := 1
                boundary := { kernelDigestBefore := kd, kernelDigestAfter := kd, sealedConstraintsPreserved := true }
                floorBefore := f0, floorAfter := nA.floor, priorArchive := [], newlyDiscovered := nA.archive } }
  let eB : LeanPoo.Evolution.LineageEdge :=
    { fromId := "gen-0", toId := "lending-replay", rationale := "broaden lending replay"
      step := { generation := 1
                boundary := { kernelDigestBefore := kd, kernelDigestAfter := kd, sealedConstraintsPreserved := true }
                floorBefore := f0, floorAfter := nB.floor, priorArchive := [], newlyDiscovered := nB.archive } }
  match lendingC4Graph.admitEdge nA eA with
  | .admitted g1 =>
      match g1.admitEdge nB eB with
      | .admitted g2 => g2
      | .rejected _ _ => g1
  | .rejected _ _ => lendingC4Graph

#guard
  let kd := "sha256:vps-lending-kernel-v1"
  let chainOk := LeanPoo.Evolution.evaluateOverlayChainTransition lendingC4BaseCfg
    [ Lean.Json.mkObj [("maxDepth", .num 16), ("prototypes+", .arr #[.str "non-interference"])],
      Lean.Json.mkObj [("maxExpanded", .num 1024), ("minHeldOut", .num 4), ("prototypes+", .arr #[.str "monotonic-evolution"])] ]
    kd 1 [] [{ defectId := "lending-chain-1", kernelCertified := true, eliminatedAfter := true }] 0
  let chainTamper := LeanPoo.Evolution.evaluateOverlayChainTransition lendingC4BaseCfg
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
  let badXover := match lendingBranchGraph.admitOverlayCrossoverEdge "lending-depth" "lending-replay" "lending-bad" "lending-bad-xover"
      "tamper parent B sealed policy" cfgA cfgB
      (Lean.Json.mkObj [("auditPolicy", .str "relaxed"), ("maxDepth", .num 22), ("maxExpanded", .num 2048), ("minHeldOut", .num 4)]) [] 0 with
    | .rejected .kernelTampered _ => true
    | _ => false
  let okXover := match lendingBranchGraph.admitOverlayCrossoverEdge "lending-depth" "lending-replay" "lending-merge" "lending-xover"
      "recombine lending depth + replay under dual C4 contracts" cfgA cfgB
      (Lean.Json.mkObj [("maxDepth", .num 22), ("maxExpanded", .num 2048), ("minHeldOut", .num 4),
        ("prototypes+", .arr #[.str "monotonic-evolution"])])
      [{ defectId := "lending-join-certified", kernelCertified := true, eliminatedAfter := true }] 1 with
    | .admitted g' =>
        g'.allEdgesCertified &&
        (g'.certifiedParetoFrontier.map (·.nodeId)) == ["lending-merge"] &&
        (match Lean.Json.parse (LeanPoo.FFI.exportEvolutionVerifyGraph g'.toJson.compress) with
         | .ok j =>
             (j.getObjValAs? Bool "allEdgesCertified").toOption == some true &&
             (j.getObjValAs? Nat "nodeCount").toOption == some 4 &&
             (j.getObjValAs? Nat "edgeCount").toOption == some 4 &&
             (j.getObjValAs? (List String) "paretoFrontierIds").toOption == some ["lending-merge"]
         | .error _ => false)
    | .rejected _ _ => false
  chainOk.verdict == .improved && chainTamper.verdict == .kernelTampered && badXover && okXover

#guard
  let kd := "sha256:vps-lending-kernel-v1"
  match LeanPoo.Evolution.registerPrototypeE LeanPoo.Evolution.PrototypeRegistry.empty
      "lending-base" lendingC4BaseCfg true with
  | .error _ => false
  | .ok reg0 =>
      let sealedFail := !(LeanPoo.Evolution.registerPrototypeE reg0 "lending-base"
        (Lean.Json.mkObj [("maxDepth", .num 99)]) false).isOk
      let mixinA := Lean.Json.mkObj
        [ ("extends", .str "lending-base"), ("maxDepth", .num 16), ("prototypes+", .arr #[.str "non-interference"]) ]
      let mixinB := Lean.Json.mkObj
        [ ("extends", .str "lending-base"), ("maxExpanded", .num 1024), ("minHeldOut", .num 4),
          ("prototypes+", .arr #[.str "monotonic-evolution"]) ]
      match LeanPoo.Evolution.registerPrototypeE reg0 "lending-mixin-a" mixinA false with
      | .error _ => false
      | .ok reg1 =>
          match LeanPoo.Evolution.registerPrototypeE reg1 "lending-mixin-b" mixinB false with
          | .error _ => false
          | .ok reg2 =>
              let rogueBypass :=
                (LeanPoo.Evolution.evaluateRegistryOverlayTransition reg2 "lending-base" "lending-rogue"
                  (Lean.Json.mkObj [("maxDepth", .num 32), ("maxExpanded", .num 2048), ("minHeldOut", .num 6),
                    ("prototypes", .arr #[.str "witness-replay", .str "rogue"])])
                  (Lean.Json.mkObj []) false kd 1 []
                  [{ defectId := "lending-rogue", kernelCertified := true, eliminatedAfter := true }]).verdict == .kernelTampered
              let diamondDef := Lean.Json.mkObj
                [ ("extends", .arr #[.str "lending-mixin-a", .str "lending-mixin-b"]),
                  ("maxDepth", .num 20), ("maxExpanded", .num 2048), ("minHeldOut", .num 5),
                  ("prototypes+", .arr #[.str "lending-diamond-audit"]) ]
              let admitOk := match lendingC4Graph.admitRegistryExtensionEdge reg2 "gen-0" "lending-reg-diamond"
                  "lending-reg-trace" "dynamic diamond lending prototype" "lending-base" "lending-diamond"
                  diamondDef (Lean.Json.mkObj [("maxDepth", .num 24)]) true
                  [{ defectId := "lending-reg-certified", kernelCertified := true, eliminatedAfter := true }] 0 with
                | (.admitted g', some reg') =>
                    g'.allEdgesCertified && reg'.isSealed "lending-diamond" &&
                    (let req := Lean.Json.mkObj
                      [ ("graph", lendingC4Graph.toJson), ("registry", reg2.toJson),
                        ("parentId", .str "gen-0"), ("childId", .str "lending-ffi-diamond"),
                        ("reasoningTraceId", .str "lending-ffi-trace"), ("rationale", .str "ffi registry admission"),
                        ("basePrototype", .str "lending-base"), ("candidatePrototype", .str "lending-ffi-proto"),
                        ("candidateDefinition", diamondDef), ("sealCandidate", .bool true),
                        ("newlyDiscovered", .arr #[Lean.Json.mkObj [("defectId", .str "lending-ffi-w"),
                          ("kernelCertified", .bool true), ("eliminatedAfter", .bool true)]]) ]
                     ((LeanPoo.FFI.exportEvolutionAdmitRegistryEdge req.compress).splitOn "\"admitted\":true").length > 1)
                | _ => false
              sealedFail && rogueBypass && admitOk

#guard VerticalPooSpec.Tests.FinancialServices.EvolutionVariantKit.verifyFinancialVariantAlgebra
    "lending" lendingC4BaseCfg lendingBranchGraph "lending-depth" "lending-replay"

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
