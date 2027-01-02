/-
  SPDX-FileCopyrightText: 2026 hardenedlinux Linux Team and Contributors
  SPDX-License-Identifier: LGPL-2.1-or-later

  Kernel Audit Test Suite for Financial Services Dafny Hard-Cases Suite #3
  (Collateralized Lending Liquidation, Interest-Accrual Precision, Multi-Step
  Auto-Seeding & `"overlay-backward"` Threat Catalogs).
-/

import LeanPoo.FFI.EvolutionExports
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

#guard match lendingBranchGraph.admitCrossoverEdge "lending-depth" "lending-replay" "lending-merge" "lending-xover"
    "recombine lending depth + replay"
    { minDepth := 22, minExpanded := 2048, minHeldOut := 4
      requiredPrototypes := ["witness-replay", "non-interference", "monotonic-evolution"] }
    (Lean.Json.mkObj []) [{ defectId := "lending-join-certified", kernelCertified := true, eliminatedAfter := true }] 1 with
  | .admitted g' =>
      g'.allEdgesCertified &&
      (g'.certifiedParetoFrontier.map (·.nodeId)) == ["lending-merge"]
  | .rejected _ _ => false

#guard match Lean.Json.parse (LeanPoo.FFI.exportEvolutionVerifyGraph
    (Lean.Json.mkObj
      [ ("rootId", .str "gen-0"),
        ("nodes", .arr #[
          Lean.Json.mkObj [("nodeId", .str "gen-0"), ("kernelDigest", .str "sha256:vps-lending-kernel-v1"),
            ("floor", Lean.Json.mkObj [("minDepth", .num 12), ("minExpanded", .num 512), ("minHeldOut", .num 2),
              ("requiredPrototypes", .arr #[.str "witness-replay"])])]]),
        ("edges", .arr #[]) ]).compress) with
  | .ok j => (j.getObjValAs? (List String) "paretoFrontierIds").toOption == some ["gen-0"]
  | .error _ => false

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
