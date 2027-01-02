import LeanPoo.FFI.EvolutionExports
import Productions.FinancialServices.EscrowReentrancyFixture
import Tests.FinancialServices.EvolutionVariantKit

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

#guard
  let kd := "sha256:vps-escrow-kernel-v1"
  let chainOk := LeanPoo.Evolution.evaluateOverlayChainTransition escrowC4BaseCfg
    [ Lean.Json.mkObj [("maxDepth", .num 16), ("prototypes+", .arr #[.str "non-interference"])],
      Lean.Json.mkObj [("maxExpanded", .num 1024), ("minHeldOut", .num 4), ("prototypes+", .arr #[.str "monotonic-evolution"])] ]
    kd 1 [] [{ defectId := "escrow-chain-1", kernelCertified := true, eliminatedAfter := true }] 0
  let chainTamper := LeanPoo.Evolution.evaluateOverlayChainTransition escrowC4BaseCfg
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
  let badXover := match escrowBranchGraph.admitOverlayCrossoverEdge "escrow-depth" "escrow-replay" "escrow-bad" "escrow-bad-xover"
      "tamper parent B sealed policy" cfgA cfgB
      (Lean.Json.mkObj [("auditPolicy", .str "relaxed"), ("maxDepth", .num 22), ("maxExpanded", .num 2048), ("minHeldOut", .num 4)]) [] 0 with
    | .rejected .kernelTampered _ => true
    | _ => false
  let okXover := match escrowBranchGraph.admitOverlayCrossoverEdge "escrow-depth" "escrow-replay" "escrow-merge" "escrow-xover"
      "recombine escrow depth + replay under dual C4 contracts" cfgA cfgB
      (Lean.Json.mkObj [("maxDepth", .num 22), ("maxExpanded", .num 2048), ("minHeldOut", .num 4),
        ("prototypes+", .arr #[.str "monotonic-evolution"])])
      [{ defectId := "escrow-join-certified", kernelCertified := true, eliminatedAfter := true }] 1 with
    | .admitted g' =>
        g'.allEdgesCertified &&
        (g'.certifiedParetoFrontier.map (·.nodeId)) == ["escrow-merge"] &&
        (match Lean.Json.parse (LeanPoo.FFI.exportEvolutionVerifyGraph g'.toJson.compress) with
         | .ok j =>
             (j.getObjValAs? Bool "allEdgesCertified").toOption == some true &&
             (j.getObjValAs? Nat "nodeCount").toOption == some 4 &&
             (j.getObjValAs? Nat "edgeCount").toOption == some 4 &&
             (j.getObjValAs? (List String) "paretoFrontierIds").toOption == some ["escrow-merge"]
         | .error _ => false)
    | .rejected _ _ => false
  chainOk.verdict == .improved && chainTamper.verdict == .kernelTampered && badXover && okXover

#guard
  let kd := "sha256:vps-escrow-kernel-v1"
  match LeanPoo.Evolution.registerPrototypeE LeanPoo.Evolution.PrototypeRegistry.empty
      "escrow-base" escrowC4BaseCfg true with
  | .error _ => false
  | .ok reg0 =>
      let sealedFail := !(LeanPoo.Evolution.registerPrototypeE reg0 "escrow-base"
        (Lean.Json.mkObj [("maxDepth", .num 99)]) false).isOk
      let mixinA := Lean.Json.mkObj
        [ ("extends", .str "escrow-base"), ("maxDepth", .num 16), ("prototypes+", .arr #[.str "non-interference"]) ]
      let mixinB := Lean.Json.mkObj
        [ ("extends", .str "escrow-base"), ("maxExpanded", .num 1024), ("minHeldOut", .num 4),
          ("prototypes+", .arr #[.str "monotonic-evolution"]) ]
      match LeanPoo.Evolution.registerPrototypeE reg0 "escrow-mixin-a" mixinA false with
      | .error _ => false
      | .ok reg1 =>
          match LeanPoo.Evolution.registerPrototypeE reg1 "escrow-mixin-b" mixinB false with
          | .error _ => false
          | .ok reg2 =>
              let rogueBypass :=
                (LeanPoo.Evolution.evaluateRegistryOverlayTransition reg2 "escrow-base" "escrow-rogue"
                  (Lean.Json.mkObj [("maxDepth", .num 32), ("maxExpanded", .num 2048), ("minHeldOut", .num 6),
                    ("prototypes", .arr #[.str "witness-replay", .str "rogue"])])
                  (Lean.Json.mkObj []) false kd 1 []
                  [{ defectId := "escrow-rogue", kernelCertified := true, eliminatedAfter := true }]).verdict == .kernelTampered
              let diamondDef := Lean.Json.mkObj
                [ ("extends", .arr #[.str "escrow-mixin-a", .str "escrow-mixin-b"]),
                  ("maxDepth", .num 20), ("maxExpanded", .num 2048), ("minHeldOut", .num 5),
                  ("prototypes+", .arr #[.str "escrow-diamond-audit"]) ]
              let admitOk := match escrowC4Graph.admitRegistryExtensionEdge reg2 "gen-0" "escrow-reg-diamond"
                  "escrow-reg-trace" "dynamic diamond escrow prototype" "escrow-base" "escrow-diamond"
                  diamondDef (Lean.Json.mkObj [("maxDepth", .num 24)]) true
                  [{ defectId := "escrow-reg-certified", kernelCertified := true, eliminatedAfter := true }] 0 with
                | (.admitted g', some reg') =>
                    g'.allEdgesCertified && reg'.isSealed "escrow-diamond" &&
                    (let req := Lean.Json.mkObj
                      [ ("graph", escrowC4Graph.toJson), ("registry", reg2.toJson),
                        ("parentId", .str "gen-0"), ("childId", .str "escrow-ffi-diamond"),
                        ("reasoningTraceId", .str "escrow-ffi-trace"), ("rationale", .str "ffi registry admission"),
                        ("basePrototype", .str "escrow-base"), ("candidatePrototype", .str "escrow-ffi-proto"),
                        ("candidateDefinition", diamondDef), ("sealCandidate", .bool true),
                        ("newlyDiscovered", .arr #[Lean.Json.mkObj [("defectId", .str "escrow-ffi-w"),
                          ("kernelCertified", .bool true), ("eliminatedAfter", .bool true)]]) ]
                     ((LeanPoo.FFI.exportEvolutionAdmitRegistryEdge req.compress).splitOn "\"admitted\":true").length > 1)
                | _ => false
              sealedFail && rogueBypass && admitOk

#guard VerticalPooSpec.Tests.FinancialServices.EvolutionVariantKit.verifyFinancialVariantAlgebra
    "escrow" escrowC4BaseCfg escrowBranchGraph "escrow-depth" "escrow-replay"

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
