/-
  SPDX-FileCopyrightText: 2026 hardenedlinux and Contributors
  SPDX-License-Identifier: Apache-2.0

  Production Supply-Chain Artifact Provenance Audit Fixture
  (`Productions.SupplyChain.ArtifactProvenanceFixture`).

  Wires `VerticalPooSpec.SupplyChain.ArtifactProvenanceMop` end-to-end into:
  1. Verifier-guided CEGIS synthesis (`LeanPoo.Challenge.runSynthesisLoop`)
     demonstrating iterative untrusted-agent convergence vs. hallucinating
     agent rejection,
  2. Top-level `LeanPoo.Challenge.fullAuditPipeline` with dynamic JSON-POO
     escalation (`supplyChainDynamicPipeline?`), and
  3. Monad-Transformer `LeanPoo.Quint.Scheduler.DispatchM Id` telemetry
     preservation audit.
-/

import VerticalPooSpec.SupplyChain.ArtifactProvenanceMop
import LeanPoo.Challenge.Audit

namespace Productions.SupplyChain.ArtifactProvenanceFixture

open Lean (Json)
open LeanPoo.Challenge
open LeanPoo.Business
open LeanPoo.Verification
open LeanPoo.Quint.Orchestrator
open LeanPoo.Quint.Scheduler
open VerticalPooSpec.SupplyChain.ArtifactProvenanceMop

/-! ## 1. Concrete Supply-Chain Release Requests & MOP/Contract Probes -/

def compliantReleaseReq : ReleaseRequest :=
  { artifactId := "pkg:oci/hardened-gateway@sha256:a1b2c3"
    digestMatched := true
    slsaLevel := 3
    rekorLogged := true
    builderTrusted := true
    sbomHashPresent := true
    emergencyFrozen := false
    signingEpoch := 2
    activeEpoch := 2 }

def frozenEmergencyReq : ReleaseRequest :=
  { compliantReleaseReq with emergencyFrozen := true }

def unsignedSbomReq : ReleaseRequest :=
  { compliantReleaseReq with sbomHashPresent := false }

def staleEpochReq : ReleaseRequest :=
  { compliantReleaseReq with signingEpoch := 1, activeEpoch := 2 }

/-! ## 2. Untrusted Agent CEGIS Loop Over Supply-Chain Mutants -/

private def forgedSupplyTrace : AttackTrace SupplyState SupplyAction :=
  { initial := initSupplyState
    steps := [(.buggySwapUnsignedDigest, { initSupplyState with unsignedSwapBreach := true })] }

/-- Round 0 proposes an invalid forged jump; round 1 responds to JSON
`SynthesisFeedback` (`positiveValid = true` with surviving mutants) with valid
kernel-checked attack traces for both mutants. -/
def supplyChainSynthesisAgent (fb : SynthesisFeedback) :
    SynthesisProposal SupplyState SupplyAction :=
  if !fb.positiveValid then
    { positiveTrace := validReleasePositiveTrace
      mutantAttacks := [("unsigned-digest-swap-mutant", forgedSupplyTrace)] }
  else
    { positiveTrace := validReleasePositiveTrace
      mutantAttacks :=
        [ ("unsigned-digest-swap-mutant", unsignedSwapAttackTrace),
          ("revoked-key-replay-mutant", revokedKeyAttackTrace) ] }

def supplyChainMutants : List (CheckedSystem SupplyState SupplyAction) :=
  [unsignedDigestSwapMutant, revokedKeyReplayMutant]

def supplyChainSynthesisOutcome : SynthesisOutcome SupplyState SupplyAction :=
  runSynthesisLoop supplyChainBusinessSpec safeReleaseSys supplyChainMutants
    supplyChainSynthesisAgent 4

/-- Finite bounded state space (`keyEpoch ∈ {1, 2}`, 64 states) for kernel-backed
backward-search refutation over `supplyChainBusinessSpec`. -/
private def supplyStateSpace : List SupplyState :=
  [false, true].flatMap fun att =>
    [false, true].flatMap fun frz =>
      [false, true].flatMap fun prom =>
        [1, 2].flatMap fun ep =>
          [false, true].flatMap fun swap =>
            [false, true].map fun rev =>
              { attested := att
                frozen := frz
                promoted := prom
                keyEpoch := ep
                unsignedSwapBreach := swap
                revokedKeyBreach := rev
                policyConflictBreach := false }

private def safeSupplyBoundedNext (s : SupplyState) : List (SupplyAction × SupplyState) :=
  (safeSupplyStepFn s).filter fun (_, s') => s'.keyEpoch ≤ 2

private def safeReleaseBackwardSys : BackwardSystem SupplyState SupplyAction where
  isInit := supplyInit
  stepRel s a s' := (a, s') ∈ safeSupplyBoundedNext s
  predecessors := forwardPredecessors supplyStateSpace safeSupplyBoundedNext
  pred_sound := forwardPredecessors_sound supplyStateSpace safeSupplyBoundedNext

/-- Challenge target combining synthesis-certified mutant probes, a non-vacuous
kernel-backed backward-search refutation probe, MOP/contract probes, and
Scheme callsite-guard checks. -/
def supplyChainAuditTarget : Target :=
  let synthProbes : List MutantProbe :=
    match supplyChainSynthesisOutcome with
    | .certified cert =>
        cert.toMutantProbes supplyChainBusinessSpec supplyChainMutants
    | .exhausted _ =>
        supplyChainMutants.map fun m =>
          { name := m.name, mandatory := true, killed := false, detail := "synthesis exhausted" }
  { name := "vertical-supply-chain-artifact-provenance"
    positiveWitnesses :=
      [ ("compliant-release-admitted",
          releaseAdmissionGate.eval compliantReleaseReq),
        ("certified-contract-promote",
          match executeCertifiedPromote compliantReleaseReq with
          | .ok inv => inv.result == .promoted
          | .error _ => false),
        ("scheme-callsite-guard-complete",
          !schemeArtifactPromoteGuard.calleeTokens.isEmpty &&
          !schemeArtifactPromoteGuard.guardTokens.isEmpty) ]
    backwardProbes :=
      [ BackwardProbe.ofBusinessSpec
          "safe-supply-chain-backward-refute"
          supplyChainBusinessSpec
          safeReleaseBackwardSys
          supplyStateSpace
          (fun tr => Json.mkObj [("steps", Lean.toJson tr.length)]) ]
    relationalProbes :=
      [ ("monotone-freeze-veto",
          let reqs := [compliantReleaseReq, frozenEmergencyReq, unsignedSbomReq, staleEpochReq]
          match reqs.find? fun r => releaseAdmissionGate.eval { r with emergencyFrozen := true } with
          | none => none
          | some bad =>
              some
                { kind := .algebraicLaw
                  property := "monotone-freeze-veto"
                  witness := Json.mkObj [("artifactId", .str bad.artifactId)]
                  expected := .bool false
                  actual := .bool true
                  note := "emergency freeze must veto release admission monotonically" }) ]
    differentialProbes :=
      [ ("mop-admission-vs-reference-oracle",
          let cases : List (String × ReleaseRequest) :=
            [ ("compliant", compliantReleaseReq),
              ("frozen", frozenEmergencyReq),
              ("unsigned-sbom", unsignedSbomReq),
              ("stale-epoch", staleEpochReq) ]
          let refGate (r : ReleaseRequest) : Bool :=
            !r.emergencyFrozen && r.digestMatched &&
            r.signingEpoch == r.activeEpoch &&
            r.slsaLevel >= 3 && r.rekorLogged
          match cases.find? fun (_, r) => releaseAdmissionGate.eval r != refGate r with
          | none => none
          | some (lbl, r) =>
              some (Json.mkObj
                [ ("case", .str lbl),
                  ("mopAdmitted", .bool (releaseAdmissionGate.eval r)),
                  ("refAdmitted", .bool (refGate r)) ])),
        ("certified-promote-vs-composed-reference",
          let cases : List (String × ReleaseRequest) :=
            [ ("compliant", compliantReleaseReq),
              ("frozen", frozenEmergencyReq),
              ("unsigned-sbom", unsignedSbomReq),
              ("stale-epoch", staleEpochReq) ]
          let refPromote (r : ReleaseRequest) : Bool :=
            !r.emergencyFrozen && r.digestMatched && r.rekorLogged &&
            r.builderTrusted && r.sbomHashPresent && r.slsaLevel >= 3
          let actualPromote (r : ReleaseRequest) : Bool :=
            match executeCertifiedPromote r with
            | .ok inv => inv.result == .promoted
            | .error _ => false
          match cases.find? fun (_, r) => actualPromote r != refPromote r with
          | none => none
          | some (lbl, r) =>
              some (Json.mkObj
                [ ("case", .str lbl),
                  ("actualPromoted", .bool (actualPromote r)),
                  ("refPromoted", .bool (refPromote r)) ])) ]
    mutants :=
      synthProbes ++
      [ { name := "emergency-freeze-promotion-bypass"
          mandatory := true
          killed := !releaseAdmissionGate.eval frozenEmergencyReq
          detail := "EmergencyFreeze :around veto blocks promotion under freeze" },
        { name := "missing-sbom-digest-contract-bypass"
          mandatory := true
          killed :=
            match executeCertifiedPromote unsignedSbomReq with
            | .error _ => true
            | .ok _ => false
          detail := "orthogonal sbomDigestContract rejects missing SBOM digest" },
        { name := "stale-signing-epoch-dispatch-bypass"
          mandatory := true
          killed := !releaseAdmissionGate.eval staleEpochReq
          detail := "BaseAttestation C4 gate blocks stale signing epoch" } ]
    quintSpec? := some supplyChainQntSpec
    hostGuards :=
      [ { label := "scheme-artifact-promote"
          spec := schemeArtifactPromoteGuard
          sourceText :=
            "(def (promote-release req)\n" ++
            "  (def bundle (artifact-release-fetch req))\n" ++
            "  (unless (slsa-rekor-epoch-and-freeze-ok? bundle req) (error \"denied\"))\n" ++
            "  (artifact-release-promote! bundle req))\n"
          filePath := "scheme/supply-chain/promote.ss" } ] }

def supplyChainAuditReport : Report :=
  fullAuditPipeline.run supplyChainAuditTarget

/-- Dynamic JSON-POO prototype overlay demonstrating agent-configurable depth
and Quint/TLC escalation without disabling sealed anti-translator stages. -/
def supplyChainDynamicConfigJson : Json :=
  Json.mkObj
    [ ("maxDepth", .num 8),
      ("maxExpanded", .num 512),
      ("prototypes", .arr #[.str "quint-escalation", .str "boundary-frontier"]) ]

def supplyChainDynamicPipeline? : Except String (Pipeline Target) :=
  applyJsonConfig defaultPipeline supplyChainDynamicConfigJson builtinRegistry

/-! ## 3. Monad-Transformer `DispatchM Id` Telemetry Check -/

def supplyChainDispatchAudit : Except DispatchError Unit × DispatchState :=
  let simStage : BackendStage :=
    { backend := .zeroCliTs, rationale := "fast supply-chain simulation" }
  let tlcStage : BackendStage :=
    { backend := .tlc, rationale := "exhaustive bounded BFS" }
  let exec : OrchestratorConfig → BackendStage → Id (Except DispatchError StageOutcome) :=
    fun _ st =>
      match st.backend with
      | .zeroCliTs =>
          .ok { backend := .zeroCliTs, status := "ok", detail := "sim passed 10k traces" }
      | .tlc =>
          .error (.backendFatal .tlc "simulated TLC heap OOM")
      | b =>
          .ok { backend := b, status := "ok", detail := "noop" }
  DispatchM.runWith (runStagesM (m := Id) exec [simStage, tlcStage]) supplyChainOrchestratorCfg {}

end Productions.SupplyChain.ArtifactProvenanceFixture
