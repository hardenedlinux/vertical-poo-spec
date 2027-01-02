/-
  SPDX-FileCopyrightText: 2026 hardenedlinux Linux Team and Contributors
  SPDX-License-Identifier: LGPL-2.1-or-later

  Verification & Axiom Hygiene Audit for Dafny Hard-Cases Suite #4
  (Auction Push-vs-Pull Griefing DoS & Unbounded Escrow Conservation).
-/

import LeanPoo.FFI.EvolutionExports
import Productions.FinancialServices.AuctionGriefingFixture
import Tests.FinancialServices.EvolutionVariantKit

namespace VerticalPooSpec.Tests.FinancialServices.AuctionGriefingAudit

open VerticalPooSpec.Production.FinancialServices.AuctionGriefingFixture
open LeanPoo.Challenge

#guard !buggyAuctionFiniteStates.isEmpty
#guard !hardenedAuctionFiniteStates.isEmpty
#guard match buggyAuctionLadderOutcome with
  | .refuted round pol tr rep =>
      round == 1 &&
      pol.extraThreats == ["push-refund-grief-lock"] &&
      tr.steps.length == 2 &&
      ((rep.getObjVal? "reproducer").toOption.bind
        (fun j => (j.getObjValAs? String "schema").toOption)) == some "leanpoo.reproducer.v1"
  | .exhaustedFrontier _ _ _ _ => false
#guard match hardenedAuctionLadderOutcome with
  | .exhaustedFrontier rounds _ _ frontier =>
      rounds == 2 &&
      (frontier.getObjValAs? String "schema").toOption == some "leanpoo.overlay-ladder-frontier.v1"
  | .refuted _ _ _ _ => false
#guard auctionPipelineAuditOk == true

/-! ## Live C4 Overlay-Bridge & Open JSON Hydration Guards -/

private def auctionC4BaseCfg : Lean.Json :=
  Lean.Json.mkObj
    [ ("$sealed", .arr #[.str "refundPattern"]),
      ("$appendOnly", .arr #[.str "prototypes"]),
      ("$min", Lean.Json.mkObj [("maxDepth", .num 12), ("maxExpanded", .num 512)]),
      ("refundPattern", .str "pull-over-push"),
      ("maxDepth", .num 12),
      ("maxExpanded", .num 512),
      ("minHeldOut", .num 2),
      ("prototypes", .arr #[.str "witness-replay"]) ]

#guard (LeanPoo.Evolution.evaluateOverlayTransition auctionC4BaseCfg
  (Lean.Json.mkObj [("maxDepth", .num 20), ("maxExpanded", .num 2048),
    ("minHeldOut", .num 3), ("prototypes+", .arr #[.str "monotonic-evolution"])])
  "sha256:vps-auction-kernel-v1" 1 []).verdict == .improved

private def auctionC4Graph : LeanPoo.Evolution.EvolutionGraph :=
  { rootId := "gen-0"
    nodes :=
      [ { nodeId := "gen-0"
          kernelDigest := "sha256:vps-auction-kernel-v1"
          floor := { minDepth := 12, minExpanded := 512, minHeldOut := 2, requiredPrototypes := ["witness-replay"] } } ]
    edges := [] }

#guard match auctionC4Graph.admitOverlayEdge
    "gen-0" "gen-1" "auction-trace" "append-only-wipe" auctionC4BaseCfg
    (Lean.Json.mkObj [("prototypes", .arr #[])]) with
  | .rejected .kernelTampered _ => true
  | _ => false

#guard match LeanPoo.Evolution.decodeEvolutionProbesFieldE
    (.arr #[Lean.Json.mkObj
      [ ("label", .str "auction-c4-hydrated"), ("kernelDigest", .str "sha256:vps-auction-kernel-v1"),
        ("baseConfig", auctionC4BaseCfg),
        ("overlayPatch", Lean.Json.mkObj [("prototypes", .arr #[])]) ]]) with
  | .ok [p] => p.verdict == .kernelTampered
  | _ => false

/-! ## Live Diamond-DAG Crossover, Certified Pareto Frontier & Evolution FFI -/

private def auctionBranchGraph : LeanPoo.Evolution.EvolutionGraph :=
  let kd := "sha256:vps-auction-kernel-v1"
  let f0 : LeanPoo.Evolution.GenerationFloor :=
    { minDepth := 12, minExpanded := 512, minHeldOut := 2, requiredPrototypes := ["witness-replay"] }
  let nA : LeanPoo.Evolution.LineageNode :=
    { nodeId := "auction-depth", parentId? := some "gen-0", generation := 1, kernelDigest := kd
      floor := { minDepth := 20, minExpanded := 512, minHeldOut := 2
                 requiredPrototypes := ["witness-replay", "non-interference"] }
      archive := [{ defectId := "auction-push-dos", kernelCertified := true, eliminatedAfter := true }] }
  let nB : LeanPoo.Evolution.LineageNode :=
    { nodeId := "auction-replay", parentId? := some "gen-0", generation := 1, kernelDigest := kd
      floor := { minDepth := 12, minExpanded := 2048, minHeldOut := 4
                 requiredPrototypes := ["witness-replay", "monotonic-evolution"] }
      archive := [{ defectId := "auction-sealed-bid-leak", kernelCertified := true, eliminatedAfter := true }] }
  let eA : LeanPoo.Evolution.LineageEdge :=
    { fromId := "gen-0", toId := "auction-depth", rationale := "deepen auction griefing"
      step := { generation := 1
                boundary := { kernelDigestBefore := kd, kernelDigestAfter := kd, sealedConstraintsPreserved := true }
                floorBefore := f0, floorAfter := nA.floor, priorArchive := [], newlyDiscovered := nA.archive } }
  let eB : LeanPoo.Evolution.LineageEdge :=
    { fromId := "gen-0", toId := "auction-replay", rationale := "broaden auction replay"
      step := { generation := 1
                boundary := { kernelDigestBefore := kd, kernelDigestAfter := kd, sealedConstraintsPreserved := true }
                floorBefore := f0, floorAfter := nB.floor, priorArchive := [], newlyDiscovered := nB.archive } }
  match auctionC4Graph.admitEdge nA eA with
  | .admitted g1 =>
      match g1.admitEdge nB eB with
      | .admitted g2 => g2
      | .rejected _ _ => g1
  | .rejected _ _ => auctionC4Graph

#guard
  let kd := "sha256:vps-auction-kernel-v1"
  let chainOk := LeanPoo.Evolution.evaluateOverlayChainTransition auctionC4BaseCfg
    [ Lean.Json.mkObj [("maxDepth", .num 16), ("prototypes+", .arr #[.str "non-interference"])],
      Lean.Json.mkObj [("maxExpanded", .num 1024), ("minHeldOut", .num 4), ("prototypes+", .arr #[.str "monotonic-evolution"])] ]
    kd 1 [] [{ defectId := "auction-chain-1", kernelCertified := true, eliminatedAfter := true }] 0
  let chainTamper := LeanPoo.Evolution.evaluateOverlayChainTransition auctionC4BaseCfg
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
  let badXover := match auctionBranchGraph.admitOverlayCrossoverEdge "auction-depth" "auction-replay" "auction-bad" "auction-bad-xover"
      "tamper parent B sealed policy" cfgA cfgB
      (Lean.Json.mkObj [("auditPolicy", .str "relaxed"), ("maxDepth", .num 22), ("maxExpanded", .num 2048), ("minHeldOut", .num 4)]) [] 0 with
    | .rejected .kernelTampered _ => true
    | _ => false
  let okXover := match auctionBranchGraph.admitOverlayCrossoverEdge "auction-depth" "auction-replay" "auction-merge" "auction-xover"
      "recombine auction depth + replay under dual C4 contracts" cfgA cfgB
      (Lean.Json.mkObj [("maxDepth", .num 22), ("maxExpanded", .num 2048), ("minHeldOut", .num 4),
        ("prototypes+", .arr #[.str "monotonic-evolution"])])
      [{ defectId := "auction-join-certified", kernelCertified := true, eliminatedAfter := true }] 1 with
    | .admitted g' =>
        g'.allEdgesCertified &&
        (g'.certifiedParetoFrontier.map (·.nodeId)) == ["auction-merge"] &&
        (match Lean.Json.parse (LeanPoo.FFI.exportEvolutionVerifyGraph g'.toJson.compress) with
         | .ok j =>
             (j.getObjValAs? Bool "allEdgesCertified").toOption == some true &&
             (j.getObjValAs? Nat "nodeCount").toOption == some 4 &&
             (j.getObjValAs? Nat "edgeCount").toOption == some 4 &&
             (j.getObjValAs? (List String) "paretoFrontierIds").toOption == some ["auction-merge"]
         | .error _ => false)
    | .rejected _ _ => false
  chainOk.verdict == .improved && chainTamper.verdict == .kernelTampered && badXover && okXover

#guard
  let kd := "sha256:vps-auction-kernel-v1"
  match LeanPoo.Evolution.registerPrototypeE LeanPoo.Evolution.PrototypeRegistry.empty
      "auction-base" auctionC4BaseCfg true with
  | .error _ => false
  | .ok reg0 =>
      let sealedFail := !(LeanPoo.Evolution.registerPrototypeE reg0 "auction-base"
        (Lean.Json.mkObj [("maxDepth", .num 99)]) false).isOk
      let mixinA := Lean.Json.mkObj
        [ ("extends", .str "auction-base"), ("maxDepth", .num 16), ("prototypes+", .arr #[.str "non-interference"]) ]
      let mixinB := Lean.Json.mkObj
        [ ("extends", .str "auction-base"), ("maxExpanded", .num 1024), ("minHeldOut", .num 4),
          ("prototypes+", .arr #[.str "monotonic-evolution"]) ]
      match LeanPoo.Evolution.registerPrototypeE reg0 "auction-mixin-a" mixinA false with
      | .error _ => false
      | .ok reg1 =>
          match LeanPoo.Evolution.registerPrototypeE reg1 "auction-mixin-b" mixinB false with
          | .error _ => false
          | .ok reg2 =>
              let rogueBypass :=
                (LeanPoo.Evolution.evaluateRegistryOverlayTransition reg2 "auction-base" "auction-rogue"
                  (Lean.Json.mkObj [("maxDepth", .num 32), ("maxExpanded", .num 2048), ("minHeldOut", .num 6),
                    ("prototypes", .arr #[.str "witness-replay", .str "rogue"])])
                  (Lean.Json.mkObj []) false kd 1 []
                  [{ defectId := "auction-rogue", kernelCertified := true, eliminatedAfter := true }]).verdict == .kernelTampered
              let diamondDef := Lean.Json.mkObj
                [ ("extends", .arr #[.str "auction-mixin-a", .str "auction-mixin-b"]),
                  ("maxDepth", .num 20), ("maxExpanded", .num 2048), ("minHeldOut", .num 5),
                  ("prototypes+", .arr #[.str "auction-diamond-audit"]) ]
              let admitOk := match auctionC4Graph.admitRegistryExtensionEdge reg2 "gen-0" "auction-reg-diamond"
                  "auction-reg-trace" "dynamic diamond auction prototype" "auction-base" "auction-diamond"
                  diamondDef (Lean.Json.mkObj [("maxDepth", .num 24)]) true
                  [{ defectId := "auction-reg-certified", kernelCertified := true, eliminatedAfter := true }] 0 with
                | (.admitted g', some reg') =>
                    g'.allEdgesCertified && reg'.isSealed "auction-diamond" &&
                    (let req := Lean.Json.mkObj
                      [ ("graph", auctionC4Graph.toJson), ("registry", reg2.toJson),
                        ("parentId", .str "gen-0"), ("childId", .str "auction-ffi-diamond"),
                        ("reasoningTraceId", .str "auction-ffi-trace"), ("rationale", .str "ffi registry admission"),
                        ("basePrototype", .str "auction-base"), ("candidatePrototype", .str "auction-ffi-proto"),
                        ("candidateDefinition", diamondDef), ("sealCandidate", .bool true),
                        ("newlyDiscovered", .arr #[Lean.Json.mkObj [("defectId", .str "auction-ffi-w"),
                          ("kernelCertified", .bool true), ("eliminatedAfter", .bool true)]]) ]
                     ((LeanPoo.FFI.exportEvolutionAdmitRegistryEdge req.compress).splitOn "\"admitted\":true").length > 1)
                | _ => false
              sealedFail && rogueBypass && admitOk

#guard VerticalPooSpec.Tests.FinancialServices.EvolutionVariantKit.verifyFinancialVariantAlgebra
    "auction" auctionC4BaseCfg auctionBranchGraph "auction-depth" "auction-replay"

#print axioms VerticalPooSpec.Production.FinancialServices.AuctionGriefingFixture.hardenedAuction_step_preserves_conservation
#print axioms VerticalPooSpec.Production.FinancialServices.AuctionGriefingFixture.hardenedAuction_reachable_preserves_conservation
#print axioms VerticalPooSpec.Production.FinancialServices.AuctionGriefingFixture.buggy_auction_ladder_disproved
#print axioms VerticalPooSpec.Production.FinancialServices.AuctionGriefingFixture.hardened_auction_liveness_certified
#print axioms VerticalPooSpec.Production.FinancialServices.AuctionGriefingFixture.weak_auction_inv_cti_disproved
#print axioms VerticalPooSpec.Production.FinancialServices.AuctionGriefingFixture.buggy_auction_griefing_trap_certified
#print axioms VerticalPooSpec.Production.FinancialServices.AuctionGriefingFixture.buggy_auction_assumption_collapse_disproved
#print axioms VerticalPooSpec.Production.FinancialServices.AuctionGriefingFixture.buggy_auction_interleaving_disproved
#print axioms VerticalPooSpec.Production.FinancialServices.AuctionGriefingFixture.buggy_auction_migration_breakage_disproved
#print axioms VerticalPooSpec.Production.FinancialServices.AuctionGriefingFixture.buggy_auction_isomorphic_bid_scale_disproved
#print axioms VerticalPooSpec.Production.FinancialServices.AuctionGriefingFixture.buggy_auction_sealed_bid_nonInterference_disproved
#print axioms VerticalPooSpec.Production.FinancialServices.AuctionGriefingFixture.buggy_auction_host_replay_disproved
#print axioms VerticalPooSpec.Production.FinancialServices.AuctionGriefingFixture.buggy_auction_evolution_regression_disproved

end VerticalPooSpec.Tests.FinancialServices.AuctionGriefingAudit
