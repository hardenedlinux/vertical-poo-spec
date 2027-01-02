import LeanPoo.FFI.EvolutionExports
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
#guard match buggyEscrowRoundingProbe.run {} with | .refuted "rounding-dust-arbitrage" _ _ => true | _ => false
#guard match buggyEscrowReentrancyBypassProbe.run {} with | .refuted "reentrancy-callback-bypass" _ _ => true | _ => false
#guard match buggyEscrowItfProbe.run {} with | .refuted "external-itf-refutation" _ _ => true | _ => false
#guard match overConstrainedEscrowLivenessProbe.run {} with | .livenessBroken "legitimate-escrow-settled" _ _ => true | _ => false
#guard match hardenedEscrowSplitProbe.run {} with | .survived _ (_ :: _) => true | _ => false
#guard match hardenedEscrowReentrancyProbe.run {} with | .survived _ (_ :: _) => true | _ => false
#guard match hardenedEscrowFeeDustProbe.run {} with | .survived _ (_ :: _) => true | _ => false
#guard match hardenedEscrowRoundingProbe.run {} with | .survived _ (_ :: _) => true | _ => false
#guard match hardenedEscrowReentrancyBypassProbe.run {} with | .survived _ (_ :: _) => true | _ => false
#guard match hardenedEscrowItfProbe.run {} with | .survived _ (_ :: _) => true | _ => false
#guard match hardenedEscrowLivenessProbe.run {} with | .survived _ (_ :: _) => true | _ => false
#guard escrowPipelineAuditOk == true

/-! ## Live C4 Overlay-Bridge & Open JSON Hydration Guards -/

private def escrowC4BaseCfg : Lean.Json :=
  Lean.Json.mkObj
    [ ("$sealed", .arr #[.str "reentrancyGuard"]),
      ("$appendOnly", .arr #[.str "prototypes"]),
      ("$min", Lean.Json.mkObj [("maxDepth", .num 12), ("maxExpanded", .num 512)]),
      ("reentrancyGuard", .str "checks-effects-interactions"),
      ("maxDepth", .num 12),
      ("maxExpanded", .num 512),
      ("minHeldOut", .num 2),
      ("prototypes", .arr #[.str "witness-replay"]) ]

#guard (LeanPoo.Evolution.evaluateOverlayTransition escrowC4BaseCfg
  (Lean.Json.mkObj [("maxDepth", .num 20), ("maxExpanded", .num 2048),
    ("minHeldOut", .num 3), ("prototypes+", .arr #[.str "monotonic-evolution"])])
  "sha256:vps-escrow-kernel-v1" 1 []).verdict == .improved

private def escrowC4Graph : LeanPoo.Evolution.EvolutionGraph :=
  { rootId := "gen-0"
    nodes :=
      [ { nodeId := "gen-0"
          kernelDigest := "sha256:vps-escrow-kernel-v1"
          floor := { minDepth := 12, minExpanded := 512, minHeldOut := 2, requiredPrototypes := ["witness-replay"] } } ]
    edges := [] }

#guard match escrowC4Graph.admitOverlayEdge
    "gen-0" "gen-1" "escrow-trace" "sealed-guard-override" escrowC4BaseCfg
    (Lean.Json.mkObj [("reentrancyGuard", .str "disabled")]) with
  | .rejected .kernelTampered _ => true
  | _ => false

#guard match LeanPoo.Evolution.decodeEvolutionProbesFieldE
    (.arr #[Lean.Json.mkObj
      [ ("label", .str "escrow-c4-uncertified"), ("kernelDigest", .str "sha256:vps-escrow-kernel-v1"),
        ("baseConfig", escrowC4BaseCfg),
        ("overlayPatch", Lean.Json.mkObj [("maxDepth", .num 20), ("prototypes+", .arr #[.str "monotonic-evolution"])]),
        ("newlyDiscovered", .arr #[Lean.Json.mkObj [("defectId", .str "escrow-guess"), ("kernelCertified", .bool false)]]) ]]) with
  | .ok [p] => p.verdict == .regressed
  | _ => false

/-! ## Live Diamond-DAG Crossover, Certified Pareto Frontier & Evolution FFI -/

private def escrowBranchGraph : LeanPoo.Evolution.EvolutionGraph :=
  let kd := "sha256:vps-escrow-kernel-v1"
  let f0 : LeanPoo.Evolution.GenerationFloor :=
    { minDepth := 12, minExpanded := 512, minHeldOut := 2, requiredPrototypes := ["witness-replay"] }
  let nA : LeanPoo.Evolution.LineageNode :=
    { nodeId := "escrow-depth", parentId? := some "gen-0", generation := 1, kernelDigest := kd
      floor := { minDepth := 20, minExpanded := 512, minHeldOut := 2
                 requiredPrototypes := ["witness-replay", "non-interference"] }
      archive := [{ defectId := "escrow-reentrancy-double", kernelCertified := true, eliminatedAfter := true }] }
  let nB : LeanPoo.Evolution.LineageNode :=
    { nodeId := "escrow-replay", parentId? := some "gen-0", generation := 1, kernelDigest := kd
      floor := { minDepth := 12, minExpanded := 2048, minHeldOut := 4
                 requiredPrototypes := ["witness-replay", "monotonic-evolution"] }
      archive := [{ defectId := "escrow-split-smurf", kernelCertified := true, eliminatedAfter := true }] }
  let eA : LeanPoo.Evolution.LineageEdge :=
    { fromId := "gen-0", toId := "escrow-depth", rationale := "deepen escrow reentrancy"
      step := { generation := 1
                boundary := { kernelDigestBefore := kd, kernelDigestAfter := kd, sealedConstraintsPreserved := true }
                floorBefore := f0, floorAfter := nA.floor, priorArchive := [], newlyDiscovered := nA.archive } }
  let eB : LeanPoo.Evolution.LineageEdge :=
    { fromId := "gen-0", toId := "escrow-replay", rationale := "broaden escrow replay"
      step := { generation := 1
                boundary := { kernelDigestBefore := kd, kernelDigestAfter := kd, sealedConstraintsPreserved := true }
                floorBefore := f0, floorAfter := nB.floor, priorArchive := [], newlyDiscovered := nB.archive } }
  match escrowC4Graph.admitEdge nA eA with
  | .admitted g1 =>
      match g1.admitEdge nB eB with
      | .admitted g2 => g2
      | .rejected _ _ => g1
  | .rejected _ _ => escrowC4Graph

#guard match escrowBranchGraph.admitCrossoverEdge "escrow-depth" "escrow-replay" "escrow-merge" "escrow-xover"
    "recombine escrow depth + replay"
    { minDepth := 22, minExpanded := 2048, minHeldOut := 4
      requiredPrototypes := ["witness-replay", "non-interference", "monotonic-evolution"] }
    (Lean.Json.mkObj []) [{ defectId := "escrow-join-certified", kernelCertified := true, eliminatedAfter := true }] 1 with
  | .admitted g' =>
      g'.allEdgesCertified &&
      (g'.certifiedParetoFrontier.map (·.nodeId)) == ["escrow-merge"]
  | .rejected _ _ => false

#guard match Lean.Json.parse (LeanPoo.FFI.exportEvolutionVerifyGraph
    (Lean.Json.mkObj
      [ ("rootId", .str "gen-0"),
        ("nodes", .arr #[
          Lean.Json.mkObj [("nodeId", .str "gen-0"), ("kernelDigest", .str "sha256:vps-escrow-kernel-v1"),
            ("floor", Lean.Json.mkObj [("minDepth", .num 12), ("minExpanded", .num 512), ("minHeldOut", .num 2),
              ("requiredPrototypes", .arr #[.str "witness-replay"])])]]),
        ("edges", .arr #[]) ]).compress) with
  | .ok j => (j.getObjValAs? (List String) "paretoFrontierIds").toOption == some ["gen-0"]
  | .error _ => false

/-! ## Kernel Axiom Audit (`0 sorryAx`, `0 Lean.ofReduceBool`, `0 SMT`) -/

#print axioms buggy_floor_fee_dust_arbitrage_refuted
#print axioms hardened_ceil_fee_subadditive_unbounded
#print axioms hardenedEscrowStep_preserves_invariant
#print axioms hardenedEscrow_reachable_preserves_invariant
#print axioms escrowStatefulFailClosedLaw
#print axioms buggy_escrow_split_smurfing_disproved
#print axioms buggy_escrow_reentrancy_disproved
#print axioms buggy_escrow_fee_dust_disproved
#print axioms buggy_escrow_rounding_arbitrage_disproved
#print axioms buggy_escrow_reentrancy_bypass_disproved
#print axioms buggy_escrow_itf_disproved
#print axioms hardened_escrow_liveness_certified
#print axioms buggy_escrow_cti_disproved
#print axioms buggy_escrow_assumption_collapse_disproved
#print axioms buggy_escrow_interleaving_disproved
#print axioms buggy_escrow_migration_breakage_disproved
#print axioms buggy_escrow_isomorphic_unit_scale_disproved
#print axioms buggy_escrow_cross_vault_nonInterference_disproved
#print axioms buggy_escrow_host_replay_disproved
#print axioms buggy_escrow_evolution_uncertified_disproved

end VerticalPooSpec.Tests.FinancialServices.EscrowReentrancyAudit
