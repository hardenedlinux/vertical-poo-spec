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

end Productions.SupplyChain.ArtifactProvenanceFixture
