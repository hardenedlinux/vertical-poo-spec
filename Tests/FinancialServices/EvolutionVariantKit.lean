/-
  SPDX-FileCopyrightText: 2026 hardenedlinux Linux Team and Contributors
  SPDX-License-Identifier: LGPL-2.1-or-later

  Reusable Variant-Algebra & Dual-Parent Registry-Crossover Audit Kit for
  Financial Services Vertical Suites (`Tests.FinancialServices.EvolutionVariantKit`).
-/

import LeanPoo.Evolution
import LeanPoo.FFI.EvolutionExports

namespace VerticalPooSpec.Tests.FinancialServices.EvolutionVariantKit

open Lean (Json)
open LeanPoo.Evolution
open LeanPoo.FFI

/-- Execute the full `LeanPoo.Evolution.VariantAlgebra` `$variants` sweep +
dual-parent C3/C4 registry diamond crossover + FFI roundtrip verification for
one Financial Services production audit suite. -/
def verifyFinancialVariantAlgebra
    (tag : String) (baseCfg : Json) (branchGraph : EvolutionGraph)
    (parentAId parentBId : String) : Bool :=
  let baseName := s!"{tag}-va-base"
  let parentAProto := s!"{tag}-va-branch-a"
  let parentBProto := s!"{tag}-va-branch-b"
  match registerPrototypeE PrototypeRegistry.empty baseName baseCfg true with
  | .error _ => false
  | .ok reg0 =>
      let protoADef := Json.mkObj
        [ ("extends", .str baseName),
          ("maxDepth", .num 20),
          ("maxExpanded", .num 512),
          ("minHeldOut", .num 2),
          ("prototypes+", .arr #[.str "non-interference"]) ]
      let protoBDef := Json.mkObj
        [ ("extends", .str baseName),
          ("maxDepth", .num 12),
          ("maxExpanded", .num 2048),
          ("minHeldOut", .num 4),
          ("prototypes+", .arr #[.str "monotonic-evolution"]) ]
      match registerPrototypeE reg0 parentAProto protoADef true with
      | .error _ => false
      | .ok reg1 =>
          match registerPrototypeE reg1 parentBProto protoBDef true with
          | .error _ => false
          | .ok reg2 =>
              -- 1. Positive ancestry-locked `$variants` sweep
              let goodFamily := Json.mkObj
                [ ("extends", .str parentAProto),
                  ("$variants", .arr
                    #[ Json.mkObj
                        [ ("maxDepth", .num 22),
                          ("maxExpanded", .num 1024),
                          ("minHeldOut", .num 4),
                          ("prototypes+", .arr #[.str s!"{tag}-sweep-v1"]) ],
                       Json.mkObj
                        [ ("maxDepth", .num 26),
                          ("maxExpanded", .num 2048),
                          ("minHeldOut", .num 5),
                          ("prototypes+", .arr #[.str s!"{tag}-sweep-v2"]) ] ]) ]
              let sweepOk := match expandRegistryVariantsE reg2 baseName goodFamily with
                | .ok res =>
                    res.variants.length == 2 &&
                    res.ancestorOrder.contains baseName
                | .error _ => false
              -- 2. Negative: omitted-ancestor `$variants` sweep fails closed
              let sweepNoAncFail :=
                !(expandRegistryVariantsE reg2 baseName
                  (Json.mkObj
                    [ ("$variants", .arr
                        #[ Json.mkObj
                            [ ("maxDepth", .num 32), ("maxExpanded", .num 4096),
                              ("minHeldOut", .num 8), ("prototypes", .arr #[.str "rogue"]) ] ]) ])).isOk
              -- 3. Negative: floor-weakening variant fails closed
              let sweepWeakFail :=
                !(expandRegistryVariantsE reg2 baseName
                  (Json.mkObj
                    [ ("extends", .str parentAProto),
                      ("$variants", .arr
                        #[ Json.mkObj [("maxDepth", .num 22), ("maxExpanded", .num 1024), ("minHeldOut", .num 4)],
                           Json.mkObj [("maxDepth", .num 2), ("maxExpanded", .num 1024), ("minHeldOut", .num 4)] ]) ])).isOk
              -- 4. Negative: single-parent bypass rejected in dual-parent registry crossover
              let xoverBypassFail :=
                match branchGraph.admitRegistryCrossoverEdge reg2 parentAId parentBId
                    s!"{tag}-va-bypass" s!"{tag}-va-bypass-trace" "omit parentBProto"
                    parentAProto parentBProto s!"{tag}-va-bypass-proto"
                    (Json.mkObj
                      [ ("extends", .str parentAProto),
                        ("maxDepth", .num 24), ("maxExpanded", .num 2048), ("minHeldOut", .num 5) ])
                    (Json.mkObj []) false [] 0 with
                | (.rejected .kernelTampered _, none) => true
                | _ => false
              -- 5. Positive: dual-parent C3/C4 registry diamond crossover
              let diamondProto := s!"{tag}-va-diamond-proto"
              let diamondDef := Json.mkObj
                [ ("extends", .arr #[.str parentAProto, .str parentBProto]),
                  ("maxDepth", .num 24),
                  ("maxExpanded", .num 2048),
                  ("minHeldOut", .num 5),
                  ("prototypes+", .arr #[.str s!"{tag}-va-diamond-check"]) ]
              let xoverOk :=
                match branchGraph.admitRegistryCrossoverEdge reg2 parentAId parentBId
                    s!"{tag}-va-merge" s!"{tag}-va-merge-trace"
                    "dual-parent C3/C4 diamond crossover"
                    parentAProto parentBProto diamondProto diamondDef
                    (Json.mkObj [("maxDepth", .num 28)]) true
                    [{ defectId := s!"{tag}-va-diamond-w", kernelCertified := true, eliminatedAfter := true }] 1 with
                | (.admitted g', some reg') =>
                    g'.allEdgesCertified &&
                    reg'.isSealed diamondProto &&
                    (g'.certifiedParetoFrontier.map (·.nodeId)) == [s!"{tag}-va-merge"]
                | _ => false
              -- 6. Live FFI JSON roundtrips
              let ffiSweepReq := Json.mkObj
                [ ("registry", reg2.toJson),
                  ("basePrototype", .str baseName),
                  ("familySpec", goodFamily) ]
              let ffiSweepOk :=
                ((exportEvolutionExpandVariants ffiSweepReq.compress).splitOn "\"variantCount\":2").length > 1
              let ffiXoverReq := Json.mkObj
                [ ("graph", branchGraph.toJson),
                  ("registry", reg2.toJson),
                  ("parentAId", .str parentAId),
                  ("parentBId", .str parentBId),
                  ("childId", .str s!"{tag}-ffi-va-merge"),
                  ("reasoningTraceId", .str s!"{tag}-ffi-va-trace"),
                  ("rationale", .str "ffi registry diamond crossover"),
                  ("parentPrototypeA", .str parentAProto),
                  ("parentPrototypeB", .str parentBProto),
                  ("childPrototype", .str s!"{tag}-ffi-va-proto"),
                  ("childDefinition", diamondDef),
                  ("overlayPatch", Json.mkObj [("maxDepth", .num 28)]),
                  ("sealChild", .bool true),
                  ("newlyDiscovered", .arr
                    #[Json.mkObj
                      [ ("defectId", .str s!"{tag}-ffi-va-w"),
                        ("kernelCertified", .bool true),
                        ("eliminatedAfter", .bool true) ]]) ]
              let ffiXoverOk :=
                ((exportEvolutionAdmitRegistryCrossover ffiXoverReq.compress).splitOn "\"admitted\":true").length > 1
              sweepOk && sweepNoAncFail && sweepWeakFail && xoverBypassFail &&
                xoverOk && ffiSweepOk && ffiXoverOk

end VerticalPooSpec.Tests.FinancialServices.EvolutionVariantKit
