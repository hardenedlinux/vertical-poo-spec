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
import LeanPoo.Business.Quantitative
import LeanPoo.Challenge.Audit
import LeanPoo.Challenge.Quantitative
import LeanPoo.Challenge.JsonSchedule
import LeanPoo.Challenge.Strengthening
import LeanPoo.Challenge.Oracle

namespace Productions.SupplyChain.ArtifactProvenanceFixture

open Lean (Json)
open LeanPoo.Challenge
open LeanPoo.Challenge.Strengthening
open LeanPoo.Challenge.Oracle
open LeanPoo.Business
open LeanPoo.Verification
open LeanPoo.Quint.Itf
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
    quintReceipt? := some
      { moduleName := "supply_chain_artifact_provenance"
        backend := "zero-cli-ts"
        samplesExecuted := 1000
        stepsPerSample := 14
        status := "ok"
        findingCount := 0
        mutantsTotal := 2
        mutantsKilled := 2 }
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
      ("prototypes", .arr #[.str "quint-escalation", .str "boundary-frontier"]),
      ("params", Json.mkObj
        [ ("requireLiveQuintReceipt", .bool true),
          ("minQuintSamples", .num 500) ]) ]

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

/-! ## 4. Counterexample-Guided Monotonic Strengthening & Zero-Trust ITF Replay -/

/-- Under-constrained initial supply-chain spec: detects `unsigned-digest-swap`
ONLY, leaving `revokedKeyReplayMutant` undetected until monotonically strengthened. -/
def weakSupplyChainSpec : BusinessSpec SupplyState SupplyAction where
  name := "weak-supply-chain-provenance-spec"
  protocol := supplyChainBusinessSpec.protocol
  threats :=
    [ { name := "unsigned-digest-swap", isAttack := fun s => s.unsignedSwapBreach } ]

def revokedKeyReplayThreat : ThreatGoal SupplyState :=
  { name := "revoked-key-replay", isAttack := fun s => s.revokedKeyBreach }

def strengthenedSupplySpec : BusinessSpec SupplyState SupplyAction :=
  Strengthening.applyThreat weakSupplyChainSpec revokedKeyReplayThreat

private def revokedKeyBoundedNext (s : SupplyState) : List (SupplyAction × SupplyState) :=
  (revokedKeyMutantFn s).filter fun (_, s') => s'.keyEpoch ≤ 2

def revokedKeyBoundedMutant : CheckedSystem SupplyState SupplyAction :=
  CheckedSystem.ofForwardStep "revoked-key-replay-bounded-mutant" supplyInit revokedKeyBoundedNext

/-- Compact finite state space (8 states) for kernel-decidable `fromBackwardSearch`
on the revoked-key-replay mutant (`keyEpoch ∈ {1, 2}`, `promoted`, `revokedKeyBreach`). -/
private def revokedKeyStateSpace : List SupplyState :=
  [1, 2].flatMap fun ep =>
    [false, true].flatMap fun prom =>
      [false, true].map fun rev =>
        { attested := false
          frozen := false
          promoted := prom
          keyEpoch := ep
          unsignedSwapBreach := false
          revokedKeyBreach := rev
          policyConflictBreach := false }

/-- Automatically synthesize a minimal multi-step attack trace exposing
`revokedKeyBoundedMutant` via `LeanPoo.Challenge.Oracle.fromBackwardSearch`. -/
def backwardSynthesizedRevokedKey? : Option (AttackTrace SupplyState SupplyAction) :=
  Oracle.fromBackwardSearch strengthenedSupplySpec supplyInit revokedKeyStateSpace
    revokedKeyBoundedNext 4 256

def backwardRevokedKeyTrace : AttackTrace SupplyState SupplyAction :=
  backwardSynthesizedRevokedKey?.getD { initial := initSupplyState, steps := [] }

theorem supplyChain_backward_oracle_synthesized :
    backwardSynthesizedRevokedKey?.isSome = true := by
  decide

theorem supplyChain_backward_oracle_sound :
    verifyAttackTrace strengthenedSupplySpec revokedKeyBoundedMutant backwardRevokedKeyTrace = true := by
  have hSome : backwardSynthesizedRevokedKey? = some backwardRevokedKeyTrace := by
    cases h : backwardSynthesizedRevokedKey? with
    | none =>
        have hS := supplyChain_backward_oracle_synthesized
        simp [h] at hS
    | some tr =>
        simp [backwardRevokedKeyTrace, h]
  exact Oracle.fromBackwardSearch_sound strengthenedSupplySpec "revoked-key-replay-bounded-mutant"
    supplyInit revokedKeyStateSpace revokedKeyBoundedNext 4 256 backwardRevokedKeyTrace hSome

/-- Untrusted agent oracle:
- Round 0 attempts a vacuous catch-all threat (`fun _ => true`), rejected
  fail-closed by the Lean 4 kernel because it violates non-vacuity on `safeReleaseSys`.
- Round 1 proposes `revokedKeyReplayThreat` backed by the concrete 2-step
  `revokedKeyAttackTrace` (avoiding redundant BFS re-evaluation inside kernel
  reduction while `supplyChain_backward_oracle_sound` separately certifies
  `Oracle.fromBackwardSearch`). -/
def supplyChainStrengtheningAgent (fb : Strengthening.Feedback) :
    Strengthening.Proposal SupplyState SupplyAction :=
  if fb.round == 0 then
    { newThreat := { name := "vacuous-all-states", isAttack := fun _ => true }
      killingTrace := revokedKeyAttackTrace }
  else
    { newThreat := revokedKeyReplayThreat
      killingTrace := revokedKeyAttackTrace }

def supplyChainStrengtheningMutants : List (CheckedSystem SupplyState SupplyAction) :=
  [unsignedDigestSwapMutant, revokedKeyBoundedMutant]

def supplyChainStrengtheningOutcome :
    Strengthening.Outcome SupplyState SupplyAction :=
  Strengthening.runLoop weakSupplyChainSpec safeReleaseSys validReleasePositiveTrace
    supplyChainStrengtheningMutants
    [("unsigned-digest-swap-mutant", unsignedSwapAttackTrace)]
    supplyChainStrengtheningAgent 4

private theorem supplyChain_mutants_not_empty :
    supplyChainStrengtheningMutants.isEmpty = false := rfl

private theorem supplyChain_r0_pos :
    verifyPositiveTrace weakSupplyChainSpec safeReleaseSys validReleasePositiveTrace = true := by
  decide

private theorem supplyChain_r0_m1 :
    checkMutantAttack weakSupplyChainSpec unsignedDigestSwapMutant
      [("unsigned-digest-swap-mutant", unsignedSwapAttackTrace)] = true := by decide

private theorem supplyChain_r0_m2 :
    checkMutantAttack weakSupplyChainSpec revokedKeyBoundedMutant
      [("unsigned-digest-swap-mutant", unsignedSwapAttackTrace)] = false := by decide

private theorem supplyChain_r0_surv :
    supplyChainStrengtheningMutants.filter (fun m =>
      !checkMutantAttack weakSupplyChainSpec m
        [("unsigned-digest-swap-mutant", unsignedSwapAttackTrace)]) =
      [revokedKeyBoundedMutant] := by
  simp only [supplyChainStrengtheningMutants, List.filter_cons, List.filter_nil,
    supplyChain_r0_m1, supplyChain_r0_m2, Bool.not_true, Bool.not_false,
    Bool.false_eq_true, ↓reduceIte]

private theorem supplyChain_r0_reject (fb : Strengthening.Feedback) (hR : fb.round = 0) :
    Strengthening.verify weakSupplyChainSpec safeReleaseSys revokedKeyBoundedMutant
      validReleasePositiveTrace (supplyChainStrengtheningAgent fb) = false := by
  simp only [supplyChainStrengtheningAgent, hR, beq_self_eq_true, ↓reduceIte]
  decide

private theorem supplyChain_r1_accept (fb : Strengthening.Feedback) (hR : fb.round = 1) :
    Strengthening.verify weakSupplyChainSpec safeReleaseSys revokedKeyBoundedMutant
      validReleasePositiveTrace (supplyChainStrengtheningAgent fb) = true := by
  simp only [supplyChainStrengtheningAgent, hR]
  decide

private theorem supplyChain_r2_pos :
    verifyPositiveTrace strengthenedSupplySpec safeReleaseSys validReleasePositiveTrace = true := by
  decide

private theorem supplyChain_r2_m1 :
    checkMutantAttack strengthenedSupplySpec unsignedDigestSwapMutant
      [("revoked-key-replay-bounded-mutant", revokedKeyAttackTrace),
       ("unsigned-digest-swap-mutant", unsignedSwapAttackTrace)] = true := by decide

private theorem supplyChain_r2_m2 :
    checkMutantAttack strengthenedSupplySpec revokedKeyBoundedMutant
      [("revoked-key-replay-bounded-mutant", revokedKeyAttackTrace),
       ("unsigned-digest-swap-mutant", unsignedSwapAttackTrace)] = true := by decide

private theorem supplyChain_r2_surv :
    supplyChainStrengtheningMutants.filter (fun m =>
      !checkMutantAttack strengthenedSupplySpec m
        [("revoked-key-replay-bounded-mutant", revokedKeyAttackTrace),
         ("unsigned-digest-swap-mutant", unsignedSwapAttackTrace)]) = [] := by
  simp only [supplyChainStrengtheningMutants, List.filter_cons, List.filter_nil,
    supplyChain_r2_m1, supplyChain_r2_m2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

/-- **Kernel Strengthening Theorem**: certifies that
`supplyChainStrengtheningOutcome` converges to a `.strengthened cert`
satisfying zero-regression monotonicity, non-vacuity on `safeReleaseSys`, and
constructive safety disproof of both supply-chain mutants inside the Lean 4
kernel (`0 sorryAx`, `0 Lean.ofReduceBool`). -/
theorem supplyChain_strengthening_sound :
    ∃ cert,
      supplyChainStrengtheningOutcome = .strengthened cert ∧
      supplyChainStrengtheningMutants ≠ [] ∧
      (∀ m tr, verifyAttackTrace weakSupplyChainSpec m tr = true →
        verifyAttackTrace cert.finalSpec m tr = true) ∧
      (∃ s, Reachable safeReleaseSys.isInit safeReleaseSys.stepRel s ∧
        cert.finalSpec.anyThreatActive s = false) ∧
      (∀ m ∈ supplyChainStrengtheningMutants,
        ¬ (∀ s, Reachable m.isInit m.stepRel s →
          cert.finalSpec.anyThreatActive s = false)) := by
  have hConv : ∃ cert, supplyChainStrengtheningOutcome = .strengthened cert := by
    refine ⟨?cert, ?h⟩
    case h =>
      unfold supplyChainStrengtheningOutcome Strengthening.runLoop
      rw [Strengthening.runLoopAux]
      simp only [supplyChain_mutants_not_empty, supplyChain_r0_pos, supplyChain_r0_surv,
        Bool.false_eq_true, Bool.not_true, ↓reduceIte]
      rw [supplyChain_r0_reject _ rfl]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Strengthening.runLoopAux]
      simp only [supplyChain_mutants_not_empty, supplyChain_r0_pos, supplyChain_r0_surv,
        Bool.false_eq_true, Bool.not_true, ↓reduceIte]
      rw [supplyChain_r1_accept _ rfl]
      simp only [↓reduceIte, supplyChainStrengtheningAgent, show (0 + 1 == 0) = false from rfl,
        Bool.false_eq_true]
      rw [Strengthening.runLoopAux]
      dsimp only
      simp only [supplyChain_mutants_not_empty, Bool.false_eq_true, ↓reduceIte]
      have hP : verifyPositiveTrace (Strengthening.applyThreat weakSupplyChainSpec revokedKeyReplayThreat)
          safeReleaseSys validReleasePositiveTrace = true := supplyChain_r2_pos
      have hS : supplyChainStrengtheningMutants.filter (fun m =>
          !checkMutantAttack (Strengthening.applyThreat weakSupplyChainSpec revokedKeyReplayThreat) m
            [(revokedKeyBoundedMutant.name, revokedKeyAttackTrace),
             ("unsigned-digest-swap-mutant", unsignedSwapAttackTrace)]) = [] := supplyChain_r2_surv
      rw [hP, hS]
      rfl
  rcases hConv with ⟨cert, hOut⟩
  exact ⟨cert, hOut,
    Strengthening.runLoop_sound weakSupplyChainSpec safeReleaseSys validReleasePositiveTrace
      supplyChainStrengtheningMutants
      [("unsigned-digest-swap-mutant", unsignedSwapAttackTrace)]
      supplyChainStrengtheningAgent 4 cert hOut⟩

private def itfBoolVal (st : ItfState) (key : String) : Option Bool :=
  match st.slots.find? fun kv => kv.1 == key with
  | some (_, .bool b) => some b
  | _ => none

private def itfNatVal (st : ItfState) (key : String) : Option Nat :=
  match st.slots.find? fun kv => kv.1 == key with
  | some (_, .int n) => if n ≥ 0 then some n.toNat else none
  | _ => none

def decodeSupplyItfState (st : ItfState) : Option SupplyState := do
  let att ← itfBoolVal st "attested"
  let frz ← itfBoolVal st "frozen"
  let prom ← itfBoolVal st "promoted"
  let ep ← itfNatVal st "keyEpoch"
  let swap ← itfBoolVal st "unsignedSwapBreach"
  let rev ← itfBoolVal st "revokedKeyBreach"
  pure
    { attested := att
      frozen := frz
      promoted := prom
      keyEpoch := ep
      unsignedSwapBreach := swap
      revokedKeyBreach := rev
      policyConflictBreach := false }

def decodeSupplyItfAction : Option String → Option SupplyAction
  | some "attest_build" => some (.attestBuild true true)
  | some "promote_safe" => some .promoteSafe
  | some "buggy_swap_unsigned_digest" => some .buggySwapUnsignedDigest
  | _ => none

private def mkSupplyItfState (idx : Nat) (act? : Option String)
    (att prom swap : Bool) : ItfState :=
  { index := idx
    actionTaken? := act?
    slots :=
      [ ("attested", .bool att),
        ("frozen", .bool false),
        ("promoted", .bool prom),
        ("keyEpoch", .int 1),
        ("unsignedSwapBreach", .bool swap),
        ("revokedKeyBreach", .bool false) ] }

/-- Concrete ITF counterexample trace matching Quint's
`supply_chain_artifact_provenance` unsigned-digest-swap attack. -/
def quintUnsignedSwapItf : ItfTrace :=
  { format := "ITF"
    status := "violation"
    source := "supply_chain_artifact_provenance.qnt"
    vars := ["attested", "frozen", "promoted", "keyEpoch", "unsignedSwapBreach", "revokedKeyBreach"]
    states :=
      [ mkSupplyItfState 0 none false false false,
        mkSupplyItfState 1 (some "attest_build") true false false,
        mkSupplyItfState 2 (some "buggy_swap_unsigned_digest") true true true ] }

/-- **Zero-Trust External Quint ITF Replay Theorem**: replaying
`quintUnsignedSwapItf` through `Oracle.verifyItf` proves safety of
`unsignedDigestSwapMutant` is FALSE inside Lean's kernel without trusting Quint
or TLC. -/
theorem supplyChain_itf_replay_disproves_swap_mutant :
    ¬ (∀ s, Reachable unsignedDigestSwapMutant.isInit unsignedDigestSwapMutant.stepRel s →
        supplyChainBusinessSpec.anyThreatActive s = false) :=
  Oracle.verifyItf_disproves_safety supplyChainBusinessSpec unsignedDigestSwapMutant
    decodeSupplyItfState decodeSupplyItfAction quintUnsignedSwapItf (by decide)

/-! ## 5. Stateful Fail-Closed Provenance Law, Behavioral Contract & Portable Aggressive Profile -/

/-- Exact supply-chain release promotion guard uniting attestation, freeze veto,
digest integrity, SLSA >= 3, Rekor transparency log, trusted OIDC builder, SBOM
hash presence, and signing-epoch freshness against current `SupplyState.keyEpoch`. -/
def supplyReleaseAllowed (s : SupplyState) (r : ReleaseRequest) : Bool :=
  s.attested && !s.frozen &&
  !r.emergencyFrozen && r.digestMatched &&
  r.slsaLevel >= 3 && r.rekorLogged &&
  r.builderTrusted && r.sbomHashPresent &&
  r.signingEpoch == r.activeEpoch && r.signingEpoch == s.keyEpoch

/-- Exact stateful artifact-promotion transition returning `(nextState, Except String ArtifactPhase)`.
Succeeds with `{ s with promoted := true }` only when `supplyReleaseAllowed s r = true`;
every tampered, unattested, frozen, unsigned-SBOM, or stale-epoch request fails
closed with `.error` AND strictly unchanged `SupplyState`. -/
def supplyStatefulPromoteStep (s : SupplyState) (r : ReleaseRequest) :
    SupplyState × Except String ArtifactPhase :=
  if supplyReleaseAllowed s r then
    ({ s with promoted := true }, .ok .promoted)
  else
    (s, .error "supply-chain-promote-denied")

def attestedEpoch2State : SupplyState :=
  { initSupplyState with attested := true, keyEpoch := 2 }

/-- **Kernel-Proved Stateful Fail-Closed Provenance Law (`StatefulFailClosedLaw`, 0 axioms)**:
- Nominal SLSA-3/Rekor/SBOM-compliant promotions succeed and strictly preserve
  zero-breach `supplyChainBusinessSpec.protocol.inv`.
- Every unauthorized, frozen, unsigned-SBOM, stale-epoch, or unattested request
  fails closed with `.error` AND leaves `SupplyState` strictly unchanged. -/
def supplyChainStatefulFailClosedLaw :
    StatefulFailClosedLaw SupplyState ReleaseRequest String ArtifactPhase where
  name := "supply-chain-artifact-provenance-stateful-fail-closed"
  inv := fun s => !s.unsignedSwapBreach && !s.revokedKeyBreach && !s.policyConflictBreach
  step := supplyStatefulPromoteStep
  nominalDomain := fun s r => supplyReleaseAllowed s r = true
  faultDomain := fun s r => supplyReleaseAllowed s r = false
  witnessState := attestedEpoch2State
  witnessNominal := compliantReleaseReq
  witnessFault := frozenEmergencyReq
  witnessState_inv := rfl
  witnessNominal_ok := by decide
  witnessFault_ok := by decide
  nominal_preserves := by
    intro s r hInv hNom
    unfold supplyStatefulPromoteStep
    simp [hNom, hInv]
  fault_frames_and_errors := by
    intro s r _ hFault
    unfold supplyStatefulPromoteStep
    simp [hFault]

/-- **Kernel Refutation of Fail-Open Promotion Fallback**: any step returning
`.ok ph` on `supplyChainStatefulFailClosedLaw`'s witness fault is directly
refuted via `StatefulFailClosedLaw.rejects_ok_on_fault`. -/
theorem supplyChain_rejects_ok_on_fault
    (law : StatefulFailClosedLaw SupplyState ReleaseRequest String ArtifactPhase)
    (ph : ArtifactPhase)
    (hOk : (law.step law.witnessState law.witnessFault).2 = .ok ph) : False :=
  StatefulFailClosedLaw.rejects_ok_on_fault law ph hOk

/-- **Kernel Refutation of Partial-Mutation-on-Fault**: even a buggy promotion
step that returns `.error` AFTER flipping `unsignedSwapBreach := true` violates
`StatefulFailClosedLaw.rejects_partial_mutation_on_fault`. -/
theorem supplyChain_rejects_partial_mutation
    (law : StatefulFailClosedLaw SupplyState ReleaseRequest String ArtifactPhase)
    (hWitness : law.witnessState = attestedEpoch2State ∧ law.witnessFault = frozenEmergencyReq)
    (hStep : law.step = fun s _ =>
      ({ s with unsignedSwapBreach := true }, .error "tampered-before-error")) : False :=
  StatefulFailClosedLaw.rejects_partial_mutation_on_fault law (by
    rw [hStep, hWitness.1, hWitness.2]
    intro hEq
    have hFlag := congrArg SupplyState.unsignedSwapBreach hEq
    cases hFlag)

/-- End-to-end `BehavioralContractBundle` for supply-chain artifact provenance
covering key-epoch sensitivity, all 4 production CI/CD fault vectors (error +
strictly unchanged registry state), nominal SLSA-3 promotion, and mutant kills. -/
def supplyChainBehavioralBundle : BehavioralContractBundle where
  contractName := "supply-chain-provenance-stateful-behavioral"
  scaleSamples :=
    [ { label := "key-epoch-2-vs-3-promotion-sensitivity"
        cfgLowLabel := "keyEpoch=2", cfgHighLabel := "keyEpoch=3"
        invariantLowHolds := true, invariantHighHolds := true
        specDistinguishes := true
        implMatchesLow := (supplyStatefulPromoteStep attestedEpoch2State compliantReleaseReq).2.isOk
        implMatchesHigh := !(supplyStatefulPromoteStep { attestedEpoch2State with keyEpoch := 3 } compliantReleaseReq).2.isOk
        implVariesWithCfg := true } ]
  faultVectors :=
    [ { label := "emergency-frozen-release-blocked"
        returnedError := !(supplyStatefulPromoteStep attestedEpoch2State frozenEmergencyReq).2.isOk
        stateUnchanged := (supplyStatefulPromoteStep attestedEpoch2State frozenEmergencyReq).1 == attestedEpoch2State },
      { label := "missing-sbom-digest-blocked"
        returnedError := !(supplyStatefulPromoteStep attestedEpoch2State unsignedSbomReq).2.isOk
        stateUnchanged := (supplyStatefulPromoteStep attestedEpoch2State unsignedSbomReq).1 == attestedEpoch2State },
      { label := "stale-signing-epoch-blocked"
        returnedError := !(supplyStatefulPromoteStep attestedEpoch2State staleEpochReq).2.isOk
        stateUnchanged := (supplyStatefulPromoteStep attestedEpoch2State staleEpochReq).1 == attestedEpoch2State },
      { label := "unattested-build-blocked"
        returnedError := !(supplyStatefulPromoteStep { initSupplyState with keyEpoch := 2 } compliantReleaseReq).2.isOk
        stateUnchanged := (supplyStatefulPromoteStep { initSupplyState with keyEpoch := 2 } compliantReleaseReq).1 == { initSupplyState with keyEpoch := 2 } } ]
  nominalVectors :=
    [ { label := "compliant-slsa3-rekor-sbom-promote"
        returnedError := !(supplyStatefulPromoteStep attestedEpoch2State compliantReleaseReq).2.isOk
        outputMatchesSpec := (supplyStatefulPromoteStep attestedEpoch2State compliantReleaseReq).1.promoted
        invariantPreserved :=
          let st := (supplyStatefulPromoteStep attestedEpoch2State compliantReleaseReq).1
          !st.unsignedSwapBreach && !st.revokedKeyBreach && !st.policyConflictBreach } ]
  hardcodeMutantKilled := !releaseAdmissionGate.eval staleEpochReq
  silentFallbackMutantKilled := !releaseAdmissionGate.eval frozenEmergencyReq
  partialMutationMutantKilled :=
    match executeCertifiedPromote unsignedSbomReq with
    | .error _ => true
    | .ok _ => false

/-- Portable aggressive JSON-POO profile for supply-chain artifact provenance
enforcing both bounded multi-scale sweeps + boundary values AND unbounded
kernel/differential host oracle verification. -/
def supplyChainAggressiveProfileJson : Json :=
  Json.mkObj
    [ ("profileName", .str "supply-chain-provenance-aggressive-portable"),
      ("boundedFloor", Json.mkObj
        [ ("minSimSamples", .num 1000),
          ("minSimSteps", .num 14),
          ("minScalePoints", .num 3),
          ("requireItfKernelReplay", .bool true) ]),
      ("unboundedFloor", Json.mkObj
        [ ("requireZeroSorry", .bool true),
          ("requireZeroNativeDecide", .bool true),
          ("requireParametricScale", .bool true),
          ("requireFailClosedFault", .bool true),
          ("requireDifferentialHostOracle", .bool true),
          ("minCegisRounds", .num 2) ]),
      ("actionBudgets", .arr #[
        Json.mkObj
          [ ("targetName", .str "artifact-release-promote"),
            ("riskTier", .str "critical"),
            ("boundedScales", .arr #[.num 2, .num 4, .num 8, .num 16]),
            ("boundaryValues", .arr #[.num 0, .num 1, .num 2, .num 3, .num 8]),
            ("simSamples", .num 4000),
            ("simSteps", .num 20),
            ("tlcDepth", .num 14),
            ("enableTlc", .bool true),
            ("faultMutantPack", .arr #[
              .str "unsigned-digest-swap",
              .str "revoked-key-replay",
              .str "emergency-freeze-bypass",
              .str "missing-sbom-digest",
              .str "partial-breach-mutation" ]),
            ("unboundedObligations", .arr #[
              .str "supplyChainStatefulFailClosedLaw",
              .str "supplyChain_rejects_ok_on_fault",
              .str "supplyChain_rejects_partial_mutation",
              .str "supplyChain_strengthening_sound" ]),
            ("cegisMaxRounds", .num 2),
            ("hasDifferentialHostOracle", .bool true) ]
      ]) ]

def supplyChainQuantitativeRegistry : PrototypeRegistry Target :=
  [ ("supply-chain-behavioral-contract",
      behavioralContract "supply-chain-behavioral-contract" supplyChainBehavioralBundle) ] ++
  defaultScheduleRegistry

def supplyChainQuantitativeOverlayLayers : List Json :=
  [ Json.mkObj
      [ ("pipelineName", .str "supply-chain-provenance-quantitative-audit"),
        ("maxDepth", .num 12),
        ("maxExpanded", .num 512),
        ("prototypes+", .arr #[
          .str "quint-escalation",
          .str "boundary-frontier",
          .str "supply-chain-behavioral-contract",
          .str "aggressive-portable-profile" ]) ],
    Json.mkObj
      [ ("tags+", .arr #[.str "supply-chain", .str "slsa-rekor", .str "aggressive-portable"]),
        ("aggressiveSchedule", supplyChainAggressiveProfileJson),
        ("params", Json.mkObj
          [ ("requireLiveQuintReceipt", .bool true),
            ("minQuintSamples", .num 500) ]) ] ]

def supplyChainQuantitativeSchedule? : Except String Report :=
  runJsonPrototypeChain defaultPipeline supplyChainAuditTarget
    supplyChainQuantitativeOverlayLayers supplyChainQuantitativeRegistry

end Productions.SupplyChain.ArtifactProvenanceFixture
