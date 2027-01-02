/-
  SPDX-FileCopyrightText: 2026 hardenedlinux Linux Team and Contributors
  SPDX-License-Identifier: LGPL-2.1-or-later

  Reusable Evolution Audit Harness for Financial Services Vertical Suites
  (`Tests.FinancialServices.EvolutionAudit`).

  Verifies `VariantAlgebra` (`$variants` sweeps, dual-parent C3/C4 registry
  diamond crossover), `SweepAdmission` (monotonic sealing, atomic sweep
  admission), `LineageAudit` (`registryRefines`, `brokenSeals`,
  `extractLineageCertificateE`, `reasoningEvolutionContextE`), and live JSON
  FFI roundtrips across all Financial Services production audit suites.
-/

import LeanPoo.Evolution
import LeanPoo.Evolution.MixinEvolution
import LeanPoo.Evolution.MixinReconciliation
import LeanPoo.Evolution.AdaptiveSpecialization
import LeanPoo.Evolution.CertificateTransfer
import LeanPoo.Verification.BaseContract
import LeanPoo.Verification.CapabilityGate
import LeanPoo.Verification.SpecSoundness
import LeanPoo.Verification.PrototypeMixin
import LeanPoo.FFI.EvolutionExports
import LeanPoo.FFI.EvolutionCheckpointExports
import LeanPoo.FFI.CapabilityGateExports
import LeanPoo.FFI.SpecSoundnessExports
import LeanPoo.FFI.PrototypeMixinExports
import LeanPoo.FFI.MixinEvolutionExports
import LeanPoo.FFI.MixinReconciliationExports
import LeanPoo.FFI.AdaptiveSpecializationExports
import LeanPoo.FFI.CertificateTransferExports
import Tests.FinancialServices.EvolutionClosureAudit

namespace VerticalPooSpec.Tests.FinancialServices.EvolutionAudit

open Lean (Json)
open LeanPoo.Evolution
open LeanPoo.Verification
open LeanPoo.FFI
open VerticalPooSpec.Tests.FinancialServices.EvolutionClosureAudit

/-- Execute the full `VariantAlgebra` + `SweepAdmission` + `LineageAudit` + FFI
roundtrip verification suite for one Financial Services production audit. -/
def verifyFinancialEvolution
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
              -- 6. Live FFI JSON roundtrips (`VariantAlgebra`)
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
              -- 7. SweepAdmission + LineageAudit + Reasoning-Evolution Context & FFI roundtrips
              let unsealedName := s!"{tag}-va-unsealed"
              let unsealedDef := Json.mkObj
                [ ("extends", .str parentAProto),
                  ("maxDepth", .num 22),
                  ("maxExpanded", .num 1024),
                  ("minHeldOut", .num 3),
                  ("prototypes+", .arr #[.str s!"{tag}-pre-seal"]) ]
              let sweepAndLineageOk :=
                match registerPrototypeE reg2 unsealedName unsealedDef false with
                | .error _ => false
                | .ok regUnsealed =>
                    match sealRegistryPrototypeE regUnsealed unsealedName with
                    | .error _ => false
                    | .ok regSealed =>
                        let summaryOk :=
                          ((exportEvolutionRegistrySummary regSealed.toJson.compress).splitOn
                            "\"mutableCount\":0").length > 1
                        let sealFfiOk :=
                          ((exportEvolutionSealRegistryPrototype
                            (Json.mkObj [("registry", regUnsealed.toJson), ("name", .str unsealedName)]).compress).splitOn
                            "\"sealedCount\":4").length > 1
                        let atomicBindings : List SweepVariantBinding :=
                          [ { childId := s!"{tag}-atomic-v1"
                              protoName := s!"{tag}-atomic-p1"
                              reasoningTraceId := s!"{tag}-atomic-t1"
                              rationale := "atomic sweep branch 1"
                              sealVariant := true
                              newlyDiscovered := [{ defectId := s!"{tag}-atomic-d1", kernelCertified := true, eliminatedAfter := true }] },
                            { childId := s!"{tag}-atomic-v2"
                              protoName := s!"{tag}-atomic-p2"
                              reasoningTraceId := s!"{tag}-atomic-t2"
                              rationale := "atomic sweep branch 2"
                              sealVariant := false
                              newlyDiscovered := [{ defectId := s!"{tag}-atomic-d2", kernelCertified := true, eliminatedAfter := true }] } ]
                        let dupBindings : List SweepVariantBinding :=
                          [ { childId := s!"{tag}-dup-child"
                              protoName := s!"{tag}-dup-p1"
                              newlyDiscovered := [{ defectId := s!"{tag}-dup-d1", kernelCertified := true, eliminatedAfter := true }] },
                            { childId := s!"{tag}-dup-child"
                              protoName := s!"{tag}-dup-p2"
                              newlyDiscovered := [{ defectId := s!"{tag}-dup-d2", kernelCertified := true, eliminatedAfter := true }] } ]
                        let atomicAndLineageOk :=
                          match branchGraph.admitRegistryVariantSweep regSealed branchGraph.rootId
                              baseName goodFamily atomicBindings with
                          | .ok res =>
                              let refinesOk :=
                                registryRefines regSealed res.registry &&
                                (brokenSeals regSealed res.registry).isEmpty
                              let certOk :=
                                match extractLineageCertificateE res.graph res.registry with
                                | .ok cert => cert.allEdgesCertified
                                | .error _ => false
                              let rctxOk :=
                                match reasoningEvolutionContextE res.graph res.registry with
                                | .ok snap =>
                                    (snap.compress.splitOn "\"leanpoo.reasoning-evolution-context.v1\"").length > 1
                                | .error _ => false
                              let ffiRefOk :=
                                ((exportEvolutionVerifyRegistryRefinement
                                  (Json.mkObj [("before", regSealed.toJson), ("after", res.registry.toJson)]).compress).splitOn
                                  "\"refines\":true").length > 1
                              let ffiCertReq :=
                                (Json.mkObj [("graph", res.graph.toJson), ("registry", res.registry.toJson)]).compress
                              let ffiCertOk :=
                                ((exportEvolutionLineageCertificate ffiCertReq).splitOn
                                  "\"leanpoo.evolution-certificate.v1\"").length > 1
                              let ffiRctxOk :=
                                ((exportEvolutionReasoningContext ffiCertReq).splitOn
                                  "\"leanpoo.reasoning-evolution-context.v1\"").length > 1
                              res.graph.allEdgesCertified &&
                              res.admittedChildIds.length == 2 &&
                              res.registry.isSealed s!"{tag}-atomic-p1" &&
                              !res.registry.isSealed s!"{tag}-atomic-p2" &&
                              refinesOk && certOk && rctxOk && ffiRefOk && ffiCertOk && ffiRctxOk
                          | .error _ => false
                        let dupRejected :=
                          !(branchGraph.admitRegistryVariantSweep regSealed branchGraph.rootId
                              baseName goodFamily dupBindings).isOk
                        let ffiAtomicReq := Json.mkObj
                          [ ("graph", branchGraph.toJson),
                            ("registry", regSealed.toJson),
                            ("parentId", .str branchGraph.rootId),
                            ("basePrototype", .str baseName),
                            ("familySpec", goodFamily),
                            ("bindings", .arr
                              #[ Json.mkObj
                                  [ ("childId", .str s!"{tag}-ffi-atomic-v1"),
                                    ("protoName", .str s!"{tag}-ffi-atomic-p1"),
                                    ("sealVariant", .bool true),
                                    ("newlyDiscovered", .arr
                                      #[Json.mkObj [("defectId", .str s!"{tag}-ffi-ad1"), ("kernelCertified", .bool true), ("eliminatedAfter", .bool true)]]) ],
                                 Json.mkObj
                                  [ ("childId", .str s!"{tag}-ffi-atomic-v2"),
                                    ("protoName", .str s!"{tag}-ffi-atomic-p2"),
                                    ("sealVariant", .bool false),
                                    ("newlyDiscovered", .arr
                                      #[Json.mkObj [("defectId", .str s!"{tag}-ffi-ad2"), ("kernelCertified", .bool true), ("eliminatedAfter", .bool true)]]) ] ]) ]
                        let ffiAtomicOk :=
                          ((exportEvolutionAdmitRegistrySweep ffiAtomicReq.compress).splitOn "\"admitted\":true").length > 1
                        let rpProtoName := s!"{tag}-rp-proto"
                        let rpPropJson := Json.mkObj
                          [ ("schema", .str reasoningProposalSchema),
                            ("reasoningTraceId", .str s!"{tag}-rp-trace"),
                            ("rationale", .str "open reasoning protocol registration"),
                            ("kind", .str "register-prototype"),
                            ("name", .str rpProtoName),
                            ("prototype", Json.mkObj
                              [ ("extends", .str parentAProto),
                                ("maxDepth", .num 24),
                                ("maxExpanded", .num 1024),
                                ("minHeldOut", .num 4) ]),
                            ("sealAfter", .bool true) ]
                        let rpOk :=
                          match decodeReasoningProposalE rpPropJson with
                          | .error _ => false
                          | .ok rp =>
                              let (fbOk, gRp, regRp) := applyReasoningProposal branchGraph regSealed rp
                              let atkProp : ReasoningProposal :=
                                { schema := reasoningProposalSchema,
                                  reasoningTraceId := s!"{tag}-rp-atk",
                                  rationale := "sealed overwrite rejection test",
                                  operation := .registerPrototype rpProtoName
                                    (Json.mkObj [("maxDepth", .num 1)]) false }
                              let (fbAtk, _, regAtk) := applyReasoningProposal gRp regRp atkProp
                              let ffiRpReq := Json.mkObj
                                [ ("graph", branchGraph.toJson),
                                  ("registry", regSealed.toJson),
                                  ("proposal", rpPropJson) ]
                              let ffiRpResp := exportEvolutionApplyReasoningProposal ffiRpReq.compress
                              fbOk.admitted &&
                              fbOk.code == .accepted &&
                              registryRefines regSealed regRp &&
                              !fbAtk.admitted &&
                              fbAtk.code == .sealedViolation &&
                              regAtk.toJson.compress == regRp.toJson.compress &&
                              (ffiRpResp.splitOn "\"admitted\":true").length > 1 &&
                              (ffiRpResp.splitOn "\"code\":\"accepted\"").length > 1
                        let txProto := s!"{tag}-tx-proto"
                        let txTemp := s!"{tag}-tx-temp"
                        let txP1 : ReasoningProposal :=
                          { schema := reasoningProposalSchema,
                            reasoningTraceId := s!"{tag}-tx-1",
                            rationale := "atomic financial batch register",
                            operation := .registerPrototype txProto
                              (Json.mkObj
                                [ ("extends", .str parentAProto),
                                  ("maxDepth", .num 26),
                                  ("maxExpanded", .num 1024),
                                  ("minHeldOut", .num 4) ])
                              false }
                        let txP2 : ReasoningProposal :=
                          { schema := reasoningProposalSchema,
                            reasoningTraceId := s!"{tag}-tx-2",
                            rationale := "atomic financial batch seal",
                            operation := .sealPrototype txProto }
                        let txTempP : ReasoningProposal :=
                          { schema := reasoningProposalSchema,
                            reasoningTraceId := s!"{tag}-tx-tmp",
                            rationale := "temp financial prototype for rollback/best-effort",
                            operation := .registerPrototype txTemp
                              (Json.mkObj [("extends", .str parentAProto), ("maxDepth", .num 28)])
                              false }
                        let txAtk : ReasoningProposal :=
                          { schema := reasoningProposalSchema,
                            reasoningTraceId := s!"{tag}-tx-atk",
                            rationale := "late sealed overwrite attack",
                            operation := .registerPrototype txProto
                              (Json.mkObj [("maxDepth", .num 1)]) false }
                        let (txOut, gTx, regTx) := applyProposalBatch branchGraph regSealed
                          { schema := proposalBatchSchema,
                            sessionId := s!"{tag}-sess-atomic",
                            mode := .atomic,
                            proposals := [txP1, txP2] }
                        let (rbOut, gRb, regRb) := applyProposalBatch gTx regTx
                          { schema := proposalBatchSchema,
                            sessionId := s!"{tag}-sess-rb",
                            mode := .atomic,
                            proposals := [txTempP, txAtk] }
                        let (beOut, _, regBe) := applyProposalBatch gTx regTx
                          { schema := proposalBatchSchema,
                            sessionId := s!"{tag}-sess-be",
                            mode := .bestEffort,
                            proposals := [txTempP, txAtk] }
                        let txReplayOk :=
                          match verifyTrajectoryReplayE branchGraph regSealed s!"{tag}-replay" [txP1, txP2] with
                          | .ok (repOut, _, regRep) =>
                              repOut.committed && regRep.toJson.compress == regTx.toJson.compress
                          | .error _ => false
                        let ffiTxReq := Json.mkObj
                          [ ("graph", branchGraph.toJson),
                            ("registry", regSealed.toJson),
                            ("batch", Json.mkObj
                              [ ("schema", .str proposalBatchSchema),
                                ("sessionId", .str s!"{tag}-ffi-tx"),
                                ("mode", .str "atomic"),
                                ("proposals", .arr #[encodeReasoningProposalJson txP1, encodeReasoningProposalJson txP2]) ]) ]
                        let ffiTxResp := exportEvolutionApplyProposalBatch ffiTxReq.compress
                        let txOk :=
                          txOut.committed &&
                          txOut.appliedCount == 2 &&
                          regTx.isSealed txProto &&
                          registryRefines regSealed regTx &&
                          !rbOut.committed &&
                          rbOut.appliedCount == 0 &&
                          gRb.toJson.compress == gTx.toJson.compress &&
                          regRb.toJson.compress == regTx.toJson.compress &&
                          beOut.committed &&
                          beOut.appliedCount == 1 &&
                          beOut.rejectedCount == 1 &&
                          registryRefines regTx regBe &&
                          txReplayOk &&
                          (ffiTxResp.splitOn "\"committed\":true").length > 1
                        let cpOk :=
                          match createCheckpointE s!"{tag}-cp-0" s!"{tag}-sess-0" branchGraph regSealed s!"{tag}.cp" with
                          | .error _ => false
                          | .ok cp0 =>
                              let verOk := (verifyCheckpointE cp0 s!"{tag}.cp.ver").isOk
                              let tamperReject :=
                                !(verifyCheckpointE { cp0 with checkpointDigest := "00000000000000000000000000000000" } s!"{tag}.cp.tamp").isOk
                              let repOk :=
                                match replayFromCheckpointE cp0 s!"{tag}-cp-1" s!"{tag}-sess-1" [txP1, txP2] s!"{tag}.cp.rep" with
                                | .error _ => false
                                | .ok (cpOut, cp1) =>
                                    cpOut.committed &&
                                    cp1.kernelDigest == cp0.kernelDigest &&
                                    registryRefines cp0.registry cp1.registry &&
                                    (verifyCheckpointE cp1 s!"{tag}.cp.ver1").isOk
                              let ffiTrajReq := Json.mkObj
                                [ ("graph", branchGraph.toJson),
                                  ("registry", regSealed.toJson),
                                  ("sessionId", .str s!"{tag}-ffi-traj"),
                                  ("proposals", .arr #[encodeReasoningProposalJson txP1, encodeReasoningProposalJson txP2]) ]
                              let ffiTrajResp := exportEvolutionVerifyTrajectoryReplay ffiTrajReq.compress
                              let ffiCpReq := Json.mkObj
                                [ ("action", .str "verify"),
                                  ("checkpoint", cp0.toJson) ]
                              let ffiCpResp := exportEvolutionCheckpoint ffiCpReq.compress
                              let recSiblingProto := s!"{tag}-rec-sibling"
                              let recSibP : ReasoningProposal :=
                                { schema := reasoningProposalSchema,
                                  reasoningTraceId := s!"{tag}-rec-sib",
                                  rationale := "parallel branch prototype for reconciliation",
                                  operation := .registerPrototype recSiblingProto
                                    (Json.mkObj [("extends", .str parentBProto), ("maxDepth", .num 30)])
                                    true }
                              let recConflictP : ReasoningProposal :=
                                { schema := reasoningProposalSchema,
                                  reasoningTraceId := s!"{tag}-rec-conflict",
                                  rationale := "divergent prototype definition conflict test",
                                  operation := .registerPrototype txProto
                                    (Json.mkObj [("extends", .str parentAProto), ("maxDepth", .num 99)])
                                    true }
                              let recOk :=
                                match replayFromCheckpointE cp0 s!"{tag}-cp-a" s!"{tag}-sess-a" [txP1, txP2] s!"{tag}.rec.a",
                                      replayFromCheckpointE cp0 s!"{tag}-cp-b" s!"{tag}-sess-b" [recSibP] s!"{tag}.rec.b",
                                      replayFromCheckpointE cp0 s!"{tag}-cp-c" s!"{tag}-sess-c" [recConflictP] s!"{tag}.rec.c" with
                                | .ok (_, cpA), .ok (_, cpB), .ok (_, cpC) =>
                                    let dOk :=
                                      match diffCheckpointsE cp0 cpA s!"{tag}.rec.diff" with
                                      | .ok d => d.sameKernel && d.refines && d.brokenSeals.isEmpty
                                      | .error _ => false
                                    let mOk :=
                                      match reconcileCheckpointsE cpA cpB s!"{tag}-cp-m" s!"{tag}-sess-m" s!"{tag}.rec.m" with
                                      | .ok cpM =>
                                          registryRefines cpA.registry cpM.registry &&
                                          registryRefines cpB.registry cpM.registry &&
                                          (verifyCheckpointE cpM s!"{tag}.rec.vm").isOk
                                      | .error _ => false
                                    let cRej :=
                                      !(reconcileCheckpointsE cpA cpC s!"{tag}-cp-bad" s!"{tag}-sess-bad" s!"{tag}.rec.bad").isOk
                                    let ffiDiffResp := exportEvolutionDiffCheckpoints
                                      (Json.mkObj [("before", cp0.toJson), ("after", cpA.toJson)]).compress
                                    let ffiRecResp := exportEvolutionReconcileCheckpoints
                                      (Json.mkObj
                                        [ ("left", cpA.toJson),
                                          ("right", cpB.toJson),
                                          ("mergedCheckpointId", .str s!"{tag}-ffi-m"),
                                          ("mergedSessionId", .str s!"{tag}-ffi-sm") ]).compress
                                    let relPol : ReleasePolicy :=
                                      { expectedKernelDigest? := some cp0.kernelDigest
                                        minNodeCount := 1
                                        requiredSealedPrototypes := [baseName, txProto, recSiblingProto]
                                        requireNonRegression := true }
                                    let rgOk :=
                                      match reconcileAndGateE relPol cpA cpB s!"{tag}-cp-rg" s!"{tag}-sess-rg" (some cp0) s!"{tag}.rg" with
                                      | .ok (cpG, vG) =>
                                          vG.admitted && vG.violations.isEmpty &&
                                          cpG.kernelDigest == cp0.kernelDigest
                                      | .error _ => false
                                    let rgDenyOk :=
                                      match evaluateReleaseGateE
                                          { relPol with requiredSealedPrototypes := [baseName, s!"{tag}-missing-proto"] }
                                          cpA (some cp0) s!"{tag}.rg.deny" with
                                      | .ok vD => !vD.admitted && !vD.violations.isEmpty
                                      | .error _ => false
                                    let ffiGateResp := exportEvolutionEvaluateReleaseGate
                                      (Json.mkObj
                                        [ ("policy", relPol.toJson),
                                          ("checkpoint", cpA.toJson),
                                          ("baseline", cp0.toJson) ]).compress
                                    let ffiRgResp := exportEvolutionReconcileAndGate
                                      (Json.mkObj
                                        [ ("policy", relPol.toJson),
                                          ("left", cpA.toJson),
                                          ("right", cpB.toJson),
                                          ("mergedCheckpointId", .str s!"{tag}-ffi-rg"),
                                          ("mergedSessionId", .str s!"{tag}-ffi-srg"),
                                          ("baseline", cp0.toJson) ]).compress
                                    let finCapExt := Json.mkObj
                                      [ ("requiredSlots+", .arr #[.str "kont"]),
                                        ("slotSpecs", Json.mkObj
                                          [ ("kont", Json.mkObj
                                              [ ("whenToUse", .str "Enable KONT reasoning evolution for financial C4 policy hardening."),
                                                ("mandatoryTriggers", .arr #[.str "adaptive-overlay"]),
                                                ("requiredObligations", .arr #[.str "kernelDigest", .str "releaseGatePolicy"]),
                                                ("entrypoints", .arr #[.str "LeanPoo.Evolution.ReleaseGate"]),
                                                ("minimalTemplate", Json.mkObj
                                                  [ ("mode", .str "enabled"),
                                                    ("rationale", .str "<why KONT reasoning evolution is needed>"),
                                                    ("targetHazards", .arr #[.str "<hazard>"]),
                                                    ("providedObligations", .arr #[.str "kernelDigest", .str "releaseGatePolicy"]) ]),
                                                ("hardChecksEnforced", .arr #[.str "no-bare-boolean-escape"]) ]) ]) ]
                                    let finCapBareRej :=
                                      !(evaluateCapabilityGateE [finCapExt] ["adaptive-overlay"] []
                                          (Json.mkObj [("kont", .bool false)]) s!"{tag}.cg.bare").isOk
                                    let finCapOkDec := Json.mkObj
                                      [ ("kont", Json.mkObj
                                          [ ("mode", .str "enabled"),
                                            ("rationale", .str "Enable KONT for financial policy evolution and release gating."),
                                            ("targetHazards", .arr #[.str "floor-weakening"]),
                                            ("providedObligations", .arr #[.str "kernelDigest", .str "releaseGatePolicy"]) ]) ]
                                    let ffiCapResp := exportCapabilityEvaluateGate
                                      (Json.mkObj
                                        [ ("extensions", .arr #[finCapExt]),
                                          ("observedTriggers", .arr #[.str "adaptive-overlay"]),
                                          ("verifiedTheorems", .arr #[]),
                                          ("decisions", finCapOkDec) ]).compress
                                    let ffiSpecResp := exportSpecEvaluateSoundness
                                      (Json.mkObj
                                        [ ("extensions", .arr #[]),
                                          ("claim", Json.mkObj
                                            [ ("targetId", .str s!"{tag}-fin"),
                                              ("premiseWitnessCount", .num 2),
                                              ("uninhabitedPremises", .arr #[]),
                                              ("mutantRefutationCount", .num 2),
                                              ("hostDifferentialMismatches", .num 0),
                                              ("providedWitnessClasses", .arr #[]) ]) ]).compress
                                    let finBaseJson := Json.mkObj
                                      [ ("baseId", .str "base-financial-conservation"),
                                        ("description", .str "Reusable financial conservation & authorization backbone (project-adaptive)."),
                                        ("prototype", Json.mkObj
                                          [ ("$sealed", .arr #[.str "valueConservation"]),
                                            ("valueConservation", .bool true),
                                            ("activeInvariants+", .arr #[.str "conservation-law"]) ]) ]
                                    let finBaseContractOk :=
                                      match decodeBasePrototypeSpecE finBaseJson "fin-base" with
                                      | .error _ => false
                                      | .ok finBaseSpec =>
                                          let finSelf : BaseContractSelf :=
                                            { builtInCapabilitySlots := ["kont"]
                                              builtInCapabilityExtensions := [finCapExt]
                                              builtInBases := [finBaseSpec]
                                              builtInSoundnessExtensions := [] }
                                          let finValidClaim := Json.mkObj
                                            [ ("targetId", .str s!"{tag}-fin"),
                                              ("premiseWitnessCount", .num 2),
                                              ("uninhabitedPremises", .arr #[]),
                                              ("mutantRefutationCount", .num 2),
                                              ("hostDifferentialMismatches", .num 0),
                                              ("providedWitnessClasses", .arr #[]) ]
                                          -- Tampering with immutable Slot 1 (`kont`) in downstream JSON fails closed
                                          let tamperExt := Json.mkObj
                                            [ ("slotSpecs", Json.mkObj [("kont", Json.mkObj [("whenToUse", .str "override")])]) ]
                                          let tamperRej :=
                                            !(finSelf.evaluateDownstreamE [tamperExt] []
                                              { projectId := s!"{tag}-fin-tamper"
                                                capabilityExtensions := []
                                                capabilityDecisions := finCapOkDec
                                                selectedBases := ["base-financial-conservation"]
                                                observedTriggers := ["adaptive-overlay"]
                                                verifiedTheorems := []
                                                mixinDecisions := Json.mkObj []
                                                specialization := Json.mkObj []
                                                soundnessExtensions := []
                                                soundnessClaim := finValidClaim }
                                              s!"{tag}.bc.tamper").isOk
                                          -- Clean downstream evaluation on immutable Lean `self` succeeds
                                          let cleanOk :=
                                            match finSelf.evaluateDownstreamE [] []
                                              { projectId := s!"{tag}-fin"
                                                capabilityExtensions := []
                                                capabilityDecisions := finCapOkDec
                                                selectedBases := ["base-financial-conservation"]
                                                observedTriggers := ["adaptive-overlay"]
                                                verifiedTheorems := []
                                                mixinDecisions := Json.mkObj []
                                                specialization := Json.mkObj [("activeInvariants+", .arr #[.str s!"{tag}-spec"])]
                                                soundnessExtensions := []
                                                soundnessClaim := finValidClaim }
                                              s!"{tag}.bc" with
                                            | .ok v => v.isAdmitted
                                            | .error _ => false
                                          tamperRej && cleanOk
                                    let ffiMixinResp := exportMixinComposeAndEvaluate
                                      (Json.mkObj
                                        [ ("projectId", .str s!"{tag}-fin"),
                                          ("baseCatalog", .arr #[finBaseJson]),
                                          ("mixinCatalog", .arr #[]),
                                          ("selectedBases", .arr #[.str "base-financial-conservation"]),
                                          ("observedTriggers", .arr #[]),
                                          ("mixinDecisions", Json.mkObj []),
                                          ("specialization", Json.mkObj [("activeInvariants+", .arr #[.str s!"{tag}-spec"])]) ]).compress
                                    let ffiGuidedEvoResp := exportEvolutionStepGuidedMixin
                                      (Json.mkObj
                                        [ ("prior", Json.mkObj
                                            [ ("generation", .num 0),
                                              ("inheritedBases", .arr #[]),
                                              ("adoptedMixins", .arr #[]),
                                              ("mergedPrototype", Json.mkObj []) ]),
                                          ("baseCatalog", .arr #[finBaseJson]),
                                          ("mixinCatalog", .arr #[]),
                                          ("proposal", Json.mkObj
                                            [ ("projectId", .str s!"{tag}-fin"),
                                              ("capabilityExtensions", .arr #[finCapExt]),
                                              ("capabilityDecisions", finCapOkDec),
                                              ("selectedBases", .arr #[.str "base-financial-conservation"]),
                                              ("observedTriggers", .arr #[.str "adaptive-overlay"]),
                                              ("verifiedTheorems", .arr #[]),
                                              ("mixinDecisions", Json.mkObj []),
                                              ("specialization", Json.mkObj [("activeInvariants+", .arr #[.str s!"{tag}-spec"])]),
                                              ("soundnessExtensions", .arr #[]),
                                              ("soundnessClaim", Json.mkObj
                                                [ ("targetId", .str s!"{tag}-fin"),
                                                  ("premiseWitnessCount", .num 2),
                                                  ("uninhabitedPremises", .arr #[]),
                                                  ("mutantRefutationCount", .num 2),
                                                  ("hostDifferentialMismatches", .num 0),
                                                  ("providedWitnessClasses", .arr #[]) ]) ]) ]).compress
                                    let ffiAgendaResp := exportEvolutionReflectAgenda
                                      (Json.mkObj
                                        [ ("capabilityExtensions", .arr #[finCapExt]),
                                          ("baseCatalog", .arr #[finBaseJson]),
                                          ("mixinCatalog", .arr #[]),
                                          ("observedTriggers", .arr #[.str "adaptive-overlay"]) ]).compress
                                    let ffiReconcileResp := exportEvolutionReconcileMixins
                                      (Json.mkObj
                                        [ ("left", Json.mkObj
                                            [ ("generation", .num 1),
                                              ("inheritedBases", .arr #[.str "base-financial-conservation"]),
                                              ("adoptedMixins", .arr #[]),
                                              ("mergedPrototype", Json.mkObj [("activeInvariants", .arr #[.str "conservation-law"])]) ]),
                                          ("right", Json.mkObj
                                            [ ("generation", .num 1),
                                              ("inheritedBases", .arr #[.str "base-financial-conservation"]),
                                              ("adoptedMixins", .arr #[]),
                                              ("mergedPrototype", Json.mkObj [("activeInvariants", .arr #[.str "conservation-law"])]) ]),
                                          ("baseCatalog", .arr #[finBaseJson]),
                                          ("mixinCatalog", .arr #[]),
                                          ("proposal", Json.mkObj
                                            [ ("projectId", .str s!"{tag}-fin"),
                                              ("capabilityExtensions", .arr #[finCapExt]),
                                              ("leftCapabilityDecisions", finCapOkDec),
                                              ("rightCapabilityDecisions", Json.mkObj []),
                                              ("observedTriggers", .arr #[.str "adaptive-overlay"]),
                                              ("verifiedTheorems", .arr #[]),
                                              ("leftMixinDecisions", Json.mkObj []),
                                              ("rightMixinDecisions", Json.mkObj []),
                                              ("mergedSpecialization", Json.mkObj [("activeInvariants+", .arr #[.str s!"{tag}-spec"])]),
                                              ("soundnessExtensions", .arr #[]),
                                              ("soundnessClaim", Json.mkObj
                                                [ ("targetId", .str s!"{tag}-fin"),
                                                  ("premiseWitnessCount", .num 2),
                                                  ("uninhabitedPremises", .arr #[]),
                                                  ("mutantRefutationCount", .num 2),
                                                  ("hostDifferentialMismatches", .num 0),
                                                  ("providedWitnessClasses", .arr #[]) ]) ]) ]).compress
                                    let ffiAdaptiveResp := exportEvolutionEvaluateAdaptiveScope
                                      (Json.mkObj
                                        [ ("baseCatalog", .arr #[finBaseJson]),
                                          ("mixinCatalog", .arr #[]),
                                          ("prior", Json.mkObj
                                            [ ("generation", .num 1),
                                              ("inheritedBases", .arr #[]),
                                              ("adoptedMixins", .arr #[]),
                                              ("mergedPrototype", Json.mkObj []) ]),
                                          ("proposal", Json.mkObj
                                            [ ("projectId", .str s!"{tag}-fin-bespoke"),
                                              ("capabilityExtensions", .arr #[finCapExt]),
                                              ("capabilityDecisions", finCapOkDec),
                                              ("selectedBases", .arr #[]),
                                              ("observedTriggers", .arr #[.str "adaptive-overlay", .str "cross-border-fx-cut"]),
                                              ("verifiedTheorems", .arr #[]),
                                              ("mixinDecisions", Json.mkObj []),
                                              ("specialization", Json.mkObj [("activeInvariants+", .arr #[.str s!"{tag}-fx-cut"])]),
                                              ("soundnessExtensions", .arr #[]),
                                              ("soundnessClaim", Json.mkObj
                                                [ ("targetId", .str s!"{tag}-fin-bespoke"),
                                                  ("premiseWitnessCount", .num 2),
                                                  ("uninhabitedPremises", .arr #[]),
                                                  ("mutantRefutationCount", .num 2),
                                                  ("hostDifferentialMismatches", .num 0),
                                                  ("providedWitnessClasses", .arr #[]) ]),
                                              ("baseTriggerCoverage", .arr #[]),
                                              ("specializedCoverages", .arr #[Json.mkObj
                                                [ ("trigger", .str "cross-border-fx-cut"),
                                                  ("specializedInvariant", .str s!"{tag}-fx-cut"),
                                                  ("proofRef", .str s!"VerticalPooSpec.{tag}.fx_cut_sound") ]]) ]) ]).compress
                                    let ffiCertTransferOkResp := exportEvolutionEvaluateCertificateTransfer
                                      (Json.mkObj
                                        [ ("projectId", .str s!"{tag}-fin"),
                                          ("fromGeneration", .num 1),
                                          ("toGeneration", .num 2),
                                          ("priorLedger", .arr #[Json.mkObj
                                            [ ("obligationId", .str "base-financial-conservation"),
                                              ("kind", .str "base"),
                                              ("bindingDigest", .str s!"sha256:{tag}-cons-v1"),
                                              ("theoremRef", .str s!"VerticalPooSpec.{tag}.cons_v1"),
                                              ("kernelHash", .str "lean4:7fe270e") ]]),
                                          ("obligationDiff", Json.mkObj
                                            [ ("fromGeneration", .num 1),
                                              ("toGeneration", .num 2),
                                              ("preservedBases", .arr #[.str "base-financial-conservation"]),
                                              ("newlyRequiredMixins", .arr #[.str "mixin-fx-cut"]) ]),
                                          ("bindingDigests", Json.mkObj
                                            [ ("base-financial-conservation", .str s!"sha256:{tag}-cons-v1"),
                                              ("mixin-fx-cut", .str s!"sha256:{tag}-fx-v2") ]),
                                          ("reproofReceipts", .arr #[Json.mkObj
                                            [ ("obligationId", .str "mixin-fx-cut"),
                                              ("kind", .str "mixin"),
                                              ("bindingDigest", .str s!"sha256:{tag}-fx-v2"),
                                              ("theoremRef", .str s!"VerticalPooSpec.{tag}.fx_v2"),
                                              ("kernelHash", .str "lean4:7fe270e"),
                                              ("soundnessAdmitted", .bool true) ]]) ]).compress
                                    let ffiCertTransferStaleResp := exportEvolutionEvaluateCertificateTransfer
                                      (Json.mkObj
                                        [ ("projectId", .str s!"{tag}-fin"),
                                          ("fromGeneration", .num 1),
                                          ("toGeneration", .num 2),
                                          ("priorLedger", .arr #[Json.mkObj
                                            [ ("obligationId", .str "base-financial-conservation"),
                                              ("kind", .str "base"),
                                              ("bindingDigest", .str s!"sha256:{tag}-cons-v1"),
                                              ("theoremRef", .str s!"VerticalPooSpec.{tag}.cons_v1"),
                                              ("kernelHash", .str "lean4:7fe270e") ]]),
                                          ("obligationDiff", Json.mkObj
                                            [ ("fromGeneration", .num 1),
                                              ("toGeneration", .num 2),
                                              ("preservedBases", .arr #[.str "base-financial-conservation"]) ]),
                                          ("bindingDigests", Json.mkObj
                                            [ ("base-financial-conservation", .str s!"sha256:{tag}-forged") ]),
                                          ("reproofReceipts", .arr #[]) ]).compress
                                    let capOk := finCapBareRej && finBaseContractOk &&
                                      (ffiCapResp.splitOn "\"admitted\":true").length > 1 &&
                                      (ffiCapResp.splitOn "\"leanpoo.capability-gate-verdict.v1\"").length > 1 &&
                                      (ffiSpecResp.splitOn "\"admitted\":true").length > 1 &&
                                      (ffiMixinResp.splitOn "\"admitted\":true").length > 1 &&
                                      (ffiGuidedEvoResp.splitOn "\"committed\":true").length > 1 &&
                                      (ffiAgendaResp.splitOn "\"ok\":true").length > 1 &&
                                      (ffiReconcileResp.splitOn "\"committed\":true").length > 1 &&
                                      (ffiAdaptiveResp.splitOn "\"admitted\":true").length > 1 &&
                                      (ffiAdaptiveResp.splitOn "\"obligationDiff\"").length > 1 &&
                                      (ffiCertTransferOkResp.splitOn "\"admitted\":true").length > 1 &&
                                      (ffiCertTransferStaleResp.splitOn "\"rejected-stale-certificate\"").length > 1 &&
                                      verifyFinancialCrossGenClosure tag
                                    dOk && mOk && cRej && rgOk && rgDenyOk && capOk &&
                                      (ffiDiffResp.splitOn "\"refines\":true").length > 1 &&
                                      (ffiRecResp.splitOn "\"leanpoo.evolution-checkpoint.v1\"").length > 1 &&
                                      (ffiGateResp.splitOn "\"leanpoo.release-verdict.v1\"").length > 1 &&
                                      (ffiRgResp.splitOn "\"admitted\":true").length > 1
                                | _, _, _ => false
                              verOk && tamperReject && repOk && recOk &&
                                (ffiTrajResp.splitOn "\"committed\":true").length > 1 &&
                                (ffiCpResp.splitOn "\"valid\":true").length > 1
                        summaryOk && sealFfiOk && atomicAndLineageOk && dupRejected && ffiAtomicOk && rpOk && txOk && cpOk
              sweepOk && sweepNoAncFail && sweepWeakFail && xoverBypassFail &&
                xoverOk && ffiSweepOk && ffiXoverOk && sweepAndLineageOk

end VerticalPooSpec.Tests.FinancialServices.EvolutionAudit
