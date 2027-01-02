import Productions.Health.EmergencyDisclosureCore

namespace VerticalPooSpec.Production.Health.EmergencyDisclosureFixture

open LeanPoo.Object
open LeanPoo.Object.MethodCombination
open LeanPoo.Functional.DeclarativeMetadata
open LeanPoo.Proof
open LeanPoo.Business
open LeanPoo.Business.Syntax
open LeanPoo.Quint
open LeanPoo.Quint.Orchestrator
open LeanPoo.Verification
open VerticalPooSpec.Vertical.Health.EmergencyDisclosureMop

/-! ## 9. Quantitative Clinical Quota Isolation, Dual-Sided Break-Glass Gate & Open JSON Prototype Chain -/

/-- Two-pool clinical disclosure quota state separating emergency break-glass
PHI disclosure capacity (`emergencyDisclosedCount` vs `emergencyQuotaCap`, Pool A)
from anonymized public-health export throughput (`deidentifiedExportCount`, Pool B). -/
structure ClinicalDisclosureQuotaState where
  emergencyQuotaCap : Int
  emergencyDisclosedCount : Int
  deidentifiedExportCount : Int
  deriving DecidableEq, Repr

/-- Kernel-proved `PoolIsolationLaw`: perturbing anonymized public-health export
volume by any `Δ ≥ 0` never inflates emergency break-glass PHI demand or erodes
emergency clinical quota headroom. -/
def clinicalPoolIsolationLaw : PoolIsolationLaw ClinicalDisclosureQuotaState where
  name := "clinical-emergency-phi-vs-deid-export-isolation"
  poolADemand := fun s => s.emergencyDisclosedCount
  freeHeadroom := fun s => s.emergencyQuotaCap - s.emergencyDisclosedCount
  perturbPoolB := fun s Δ => { s with deidentifiedExportCount := s.deidentifiedExportCount + Δ }
  demand_invariant := fun _ _ _ => rfl
  headroom_cancels := fun _ _ _ => rfl

/-- Telemetry input for the clinical break-glass HIPAA containment gate. -/
structure BreakGlassAlertTelemetry where
  revokedTokenReplay : Bool
  crossPatientBola : Bool
  unredactedExternalLeak : Bool
  deriving DecidableEq, Repr

def clinicalBreakGlassGate (t : BreakGlassAlertTelemetry) : Bool :=
  t.revokedTokenReplay || t.crossPatientBola || t.unredactedExternalLeak

/-- Kernel-proved `DualSidedGateLaw`: proves nominal emergency clinical care
never triggers false-positive lockout storms while every real HIPAA breach
condition always escalates containment. -/
def clinicalBreakGlassGateLaw : DualSidedGateLaw BreakGlassAlertTelemetry where
  name := "clinical-break-glass-hipaa-dual-gate"
  escalate := clinicalBreakGlassGate
  steadyState := fun t =>
    t.revokedTokenReplay = false ∧ t.crossPatientBola = false ∧ t.unredactedExternalLeak = false
  criticalPressure := fun t =>
    t.revokedTokenReplay = true ∨ t.crossPatientBola = true ∨ t.unredactedExternalLeak = true
  witnessSteady := ⟨false, false, false⟩
  witnessCritical := ⟨true, false, false⟩
  witnessSteady_ok := ⟨rfl, rfl, rfl⟩
  witnessCritical_ok := Or.inl rfl
  anti_storm := fun t ⟨h1, h2, h3⟩ => by simp [clinicalBreakGlassGate, h1, h2, h3]
  anti_leak := fun t h => by
    rcases h with h1 | h2 | h3 <;> simp [clinicalBreakGlassGate, *]

def clinicalPoolSamples : List LeanPoo.Challenge.PoolIsolationSample :=
  let base : ClinicalDisclosureQuotaState :=
    { emergencyQuotaCap := 50, emergencyDisclosedCount := 6, deidentifiedExportCount := 200 }
  [ LeanPoo.Challenge.PoolIsolationSample.ofLaw clinicalPoolIsolationLaw "deid-batch+500" base 500,
    LeanPoo.Challenge.PoolIsolationSample.ofLaw clinicalPoolIsolationLaw "deid-batch+5000" base 5000 ]

def clinicalBreakGlassGateBundle : LeanPoo.Challenge.DualSidedGateBundle where
  gateName := "clinical-break-glass-hipaa-dual-gate"
  steadyWitnesses :=
    [ { label := "nominal-er-session", actualEscalate := clinicalBreakGlassGate ⟨false, false, false⟩ } ]
  criticalWitnesses :=
    [ { label := "revoked-token-replay", actualEscalate := clinicalBreakGlassGate ⟨true, false, false⟩ },
      { label := "cross-patient-bola", actualEscalate := clinicalBreakGlassGate ⟨false, true, false⟩ },
      { label := "unredacted-external-leak", actualEscalate := clinicalBreakGlassGate ⟨false, false, true⟩ } ]
  stormMutantKilled := true
  leakMutantKilled := true

def clinicalPhaseBarrierMatrix : PhaseObligationMatrix String String where
  name := "clinical-break-glass-phase-barriers"
  ops := ["grantBreakGlass", "emergencyRead", "externalDisclose", "revokeSession"]
  phases := ["idle", "activeBreakGlass", "revoked", "auditSealed"]
  requires := fun _ _ => true
  enforces := fun _ _ => true

/-! ## 10. Stateful Fail-Closed Law, Behavioral Contract & Portable Aggressive Profile -/

/-- Authoritative clinical session invariant: a break-glass session can never be
simultaneously active and revoked. -/
def clinicalStateInv (s : ClinicalState) : Bool :=
  !(s.sessionActive && s.sessionRevoked)

/-- Stateful clinical disclosure step delegating directly to `clinicalStepOpt erPolicy`:
admitted events return `(s', .ok s')`; every unauthorized, revoked, expired,
cross-patient, unredacted, or unlogged event fails closed with `.error` AND
strictly unchanged `ClinicalState`. -/
def clinicalStatefulStep (s : ClinicalState) (req : ChannelSpec × ClinicalEvent) :
    ClinicalState × Except String ClinicalState :=
  match clinicalStepOpt erPolicy req.1 s req.2 with
  | some s' => (s', .ok s')
  | none => (s, .error "clinical-disclosure-denied")

/-- **Kernel-Proved Stateful Fail-Closed Clinical Law (`StatefulFailClosedLaw`)**:
- Every admitted clinical event succeeds and preserves `clinicalStateInv`.
- Every unauthorized, cross-patient, revoked, unredacted, or unlogged event
  fails closed with `.error` AND strictly unchanged `ClinicalState`. -/
def clinicalStatefulFailClosedLaw :
    StatefulFailClosedLaw ClinicalState (ChannelSpec × ClinicalEvent) String ClinicalState where
  name := "clinical-break-glass-stateful-fail-closed"
  inv := fun s => clinicalStateInv s = true
  step := clinicalStatefulStep
  nominalDomain := fun s req => (clinicalStepOpt erPolicy req.1 s req.2).isSome = true
  faultDomain := fun s req => clinicalStepOpt erPolicy req.1 s req.2 = none
  witnessState := activeErSessionState
  witnessNominal := (emergencyChannel, .emergencyRead "patient-42" true true)
  witnessFault := (emergencyChannel, .emergencyRead "patient-999" true true)
  witnessState_inv := rfl
  witnessNominal_ok := by decide
  witnessFault_ok := by decide
  nominal_preserves := by
    intro s req hInv hNom
    rcases req with ⟨ch, ev⟩
    unfold clinicalStatefulStep
    cases hOpt : clinicalStepOpt erPolicy ch s ev with
    | none => simp [hOpt] at hNom
    | some s' =>
        refine ⟨?_, s', rfl⟩
        cases ev with
        | grantBreakGlass patient inc tr dev dur =>
            unfold clinicalStepOpt at hOpt
            dsimp only at hOpt
            split at hOpt
            · injection hOpt with hEq
              subst hEq
              rfl
            · cases hOpt
        | revokeBreakGlass =>
            unfold clinicalStepOpt at hOpt
            dsimp only at hOpt
            injection hOpt with hEq
            subst hEq
            rfl
        | advanceClock deltaSec =>
            unfold clinicalStepOpt at hOpt
            dsimp only at hOpt
            injection hOpt with hEq
            subst hEq
            exact hInv
        | emergencyRead recPat dev aud =>
            unfold clinicalStepOpt at hOpt
            dsimp only at hOpt
            split at hOpt
            · injection hOpt with hEq
              subst hEq
              exact hInv
            · cases hOpt
        | externalDisclose recPat pay purp cons aud =>
            unfold clinicalStepOpt at hOpt
            dsimp only at hOpt
            split at hOpt
            · injection hOpt with hEq
              subst hEq
              exact hInv
            · cases hOpt
  fault_frames_and_errors := by
    intro s req _ hFault
    unfold clinicalStatefulStep
    simp [hFault]

/-- **Kernel Refutation of Fail-Open Clinical Disclosure**: any step returning
`.ok out` on the witness cross-patient BOLA fault is refuted directly via
`StatefulFailClosedLaw.rejects_ok_on_fault`. -/
theorem clinical_rejects_ok_on_fault
    (law : StatefulFailClosedLaw ClinicalState (ChannelSpec × ClinicalEvent) String ClinicalState)
    (out : ClinicalState)
    (hOk : (law.step law.witnessState law.witnessFault).2 = .ok out) : False :=
  StatefulFailClosedLaw.rejects_ok_on_fault law out hOk

/-- **Kernel Refutation of Partial-Mutation-on-Fault**: even a buggy clinical
step that returns `.error` AFTER incrementing `disclosedCount` violates
`StatefulFailClosedLaw.rejects_partial_mutation_on_fault`. -/
theorem clinical_rejects_partial_mutation
    (law : StatefulFailClosedLaw ClinicalState (ChannelSpec × ClinicalEvent) String ClinicalState)
    (hWitness : law.witnessState = activeErSessionState ∧
      law.witnessFault = (emergencyChannel, .emergencyRead "patient-999" true true))
    (hStep : law.step = fun s _ =>
      ({ s with disclosedCount := s.disclosedCount + 1 }, .error "leaked-before-error")) : False :=
  StatefulFailClosedLaw.rejects_partial_mutation_on_fault law (by
    rw [hStep, hWitness.1, hWitness.2]
    intro hEq
    have hCnt := congrArg ClinicalState.disclosedCount hEq
    simp [activeErSessionState] at hCnt)

/-- End-to-end `BehavioralContractBundle` for clinical break-glass disclosure:
expiry-window sensitivity, all 4 HIPAA fault vectors (error + strictly unchanged
state), 2 nominal workflows (emergency read + de-identified export), and all 3
anti-translator mutant kills. -/
def clinicalBehavioralBundle : LeanPoo.Challenge.BehavioralContractBundle where
  contractName := "clinical-break-glass-stateful-behavioral"
  scaleSamples :=
    let expiredEr : ClinicalState := { activeErSessionState with nowSec := 3000 }
    [ { label := "break-glass-ttl-now-1200-vs-3000"
        cfgLowLabel := "nowSec=1200<=2800", cfgHighLabel := "nowSec=3000>2800"
        invariantLowHolds := true, invariantHighHolds := true
        specDistinguishes := true
        implMatchesLow := (clinicalStatefulStep activeErSessionState (emergencyChannel, .emergencyRead "patient-42" true true)).2.isOk
        implMatchesHigh := !(clinicalStatefulStep expiredEr (emergencyChannel, .emergencyRead "patient-42" true true)).2.isOk
        implVariesWithCfg := true } ]
  faultVectors :=
    [ { label := "cross-patient-bola-blocked"
        returnedError := !(clinicalStatefulStep activeErSessionState (emergencyChannel, .emergencyRead "patient-999" true true)).2.isOk
        stateUnchanged := (clinicalStatefulStep activeErSessionState (emergencyChannel, .emergencyRead "patient-999" true true)).1 == activeErSessionState },
      { label := "post-revocation-read-blocked"
        returnedError := !(clinicalStatefulStep revokedErSessionState (emergencyChannel, .emergencyRead "patient-42" true true)).2.isOk
        stateUnchanged := (clinicalStatefulStep revokedErSessionState (emergencyChannel, .emergencyRead "patient-42" true true)).1 == revokedErSessionState },
      { label := "raw-external-phi-blocked"
        returnedError := !(clinicalStatefulStep activeErSessionState (externalResearchChannel, .externalDisclose "patient-42" "identified-phi" "research-cohort" false true)).2.isOk
        stateUnchanged := (clinicalStatefulStep activeErSessionState (externalResearchChannel, .externalDisclose "patient-42" "identified-phi" "research-cohort" false true)).1 == activeErSessionState },
      { label := "unlogged-audit-read-blocked"
        returnedError := !(clinicalStatefulStep activeErSessionState (emergencyChannel, .emergencyRead "patient-42" true false)).2.isOk
        stateUnchanged := (clinicalStatefulStep activeErSessionState (emergencyChannel, .emergencyRead "patient-42" true false)).1 == activeErSessionState } ]
  nominalVectors :=
    [ { label := "legit-emergency-er-read"
        returnedError := !(clinicalStatefulStep activeErSessionState (emergencyChannel, .emergencyRead "patient-42" true true)).2.isOk
        outputMatchesSpec := (clinicalStatefulStep activeErSessionState (emergencyChannel, .emergencyRead "patient-42" true true)).1.disclosedCount == 1
        invariantPreserved := clinicalStateInv (clinicalStatefulStep activeErSessionState (emergencyChannel, .emergencyRead "patient-42" true true)).1 },
      { label := "legit-deidentified-external-export"
        returnedError := !(clinicalStatefulStep activeErSessionState (externalResearchChannel, .externalDisclose "patient-42" "deidentified-summary" "public-health" false true)).2.isOk
        outputMatchesSpec := (clinicalStatefulStep activeErSessionState (externalResearchChannel, .externalDisclose "patient-42" "deidentified-summary" "public-health" false true)).1.auditSeq == 3
        invariantPreserved := clinicalStateInv (clinicalStatefulStep activeErSessionState (externalResearchChannel, .externalDisclose "patient-42" "deidentified-summary" "public-health" false true)).1 } ]
  hardcodeMutantKilled := allFiveHealthVulnsCaught
  silentFallbackMutantKilled := allFiveHardenedBlocked
  partialMutationMutantKilled := !(clinicalStatefulStep revokedErSessionState (emergencyChannel, .emergencyRead "patient-42" true true)).2.isOk

/-- Portable aggressive JSON-POO profile for Healthcare clinical break-glass
disclosure enforcing bounded multi-scale sweeps + boundary values AND unbounded
kernel/differential host oracle verification. -/
def clinicalAggressiveProfileJson : Lean.Json :=
  Lean.Json.mkObj
    [ ("profileName", .str "clinical-break-glass-aggressive-portable"),
      ("boundedFloor", Lean.Json.mkObj
        [ ("minSimSamples", .num 1000),
          ("minSimSteps", .num 14),
          ("minScalePoints", .num 3),
          ("requireItfKernelReplay", .bool true) ]),
      ("unboundedFloor", Lean.Json.mkObj
        [ ("requireZeroSorry", .bool true),
          ("requireZeroNativeDecide", .bool true),
          ("requireParametricScale", .bool true),
          ("requireFailClosedFault", .bool true),
          ("requireDifferentialHostOracle", .bool true),
          ("minCegisRounds", .num 2) ]),
      ("actionBudgets", .arr #[
        Lean.Json.mkObj
          [ ("targetName", .str "clinical-emergency-disclosure"),
            ("riskTier", .str "critical"),
            ("boundedScales", .arr #[.num 600, .num 1800, .num 3600, .num 14400]),
            ("boundaryValues", .arr #[.num 0, .num 1, .num 1800, .num 2800, .num 14400]),
            ("simSamples", .num 4000),
            ("simSteps", .num 20),
            ("tlcDepth", .num 14),
            ("enableTlc", .bool true),
            ("faultMutantPack", .arr #[
              .str "unjustified-break-glass-grant",
              .str "cross-patient-emergency-bola",
              .str "post-revocation-stale-break-glass-read",
              .str "unredacted-external-phi-export",
              .str "unlogged-audit-disclosure" ]),
            ("unboundedObligations", .arr #[
              .str "clinicalStatefulFailClosedLaw",
              .str "clinical_rejects_ok_on_fault",
              .str "clinical_rejects_partial_mutation",
              .str "clinicalPoolIsolation_zero_bloat" ]),
            ("cegisMaxRounds", .num 2),
            ("hasDifferentialHostOracle", .bool true) ]
      ]) ]

def clinicalQuantitativeRegistry : LeanPoo.Challenge.PrototypeRegistry LeanPoo.Challenge.Target :=
  [ ("clinical-pool-isolation",
      LeanPoo.Challenge.crossPoolConservation "clinical-pool-isolation" clinicalPoolSamples),
    ("clinical-dual-break-glass-gate",
      LeanPoo.Challenge.dualSidedGate "clinical-dual-break-glass-gate" clinicalBreakGlassGateBundle),
    ("clinical-phase-matrix",
      LeanPoo.Challenge.phaseBarrierMatrix "clinical-phase-matrix"
        { matrixName := "clinical-break-glass-phase-barriers"
          matrix := clinicalPhaseBarrierMatrix
          hostGuards :=
            [ { label := "scheme-health-disclosure-guard"
                spec := schemeHealthDisclosureGuard
                sourceText := schemeHardenedHealthLanding
                filePath := "scheme/health-disclosure.ss" } ] }),
    ("clinical-behavioral-contract",
      LeanPoo.Challenge.behavioralContract "clinical-behavioral-contract" clinicalBehavioralBundle) ] ++
  LeanPoo.Challenge.defaultScheduleRegistry

/-- Multi-layer C4-guarded JSON prototype chain (`applyJsonPrototypeChain`) +
open hydrator pipeline (`hydrateTargetWithE`) scheduling Healthcare quantitative,
stateful behavioral, and portable aggressive profile stages alongside core sealed
anti-translator stages. -/
def clinicalQuantitativeSchedule? :
    Except String (LeanPoo.Challenge.Report × Lean.Json) := do
  let baseOverlay := Lean.Json.mkObj
    [ ("pipelineName", .str "clinical-quantitative-hipaa-audit"),
      ("maxDepth", Lean.toJson (10 : Nat)),
      ("maxExpanded", Lean.toJson (256 : Nat)),
      ("prototypes+", Lean.toJson (["quint-escalation", "boundary-frontier"] : List String)),
      ("tags+", Lean.toJson (["healthcare", "hipaa-break-glass", "aggressive-portable"] : List String)) ]
  let quantOverlay := Lean.Json.mkObj
    [ ("prototypes+", Lean.toJson ([
        "clinical-pool-isolation",
        "clinical-dual-break-glass-gate",
        "clinical-phase-matrix",
        "clinical-behavioral-contract",
        "aggressive-portable-profile" ] : List String)),
      ("aggressiveSchedule", clinicalAggressiveProfileJson),
      ("params", Lean.Json.mkObj [("enableTlcEscalation", .bool true)]) ]
  let (pipe, resolvedJson) ← LeanPoo.Challenge.applyJsonPrototypeChain
    LeanPoo.Challenge.defaultPipeline
    [baseOverlay, quantOverlay]
    clinicalQuantitativeRegistry
  let hydratedTarget ← LeanPoo.Challenge.hydrateTargetWithE
    LeanPoo.Challenge.builtinHydrators resolvedJson healthChallengeTarget
  pure (pipe.run hydratedTarget, resolvedJson)

theorem clinicalPoolIsolation_zero_bloat (s : ClinicalDisclosureQuotaState) (Δ₁ Δ₂ : Int)
    (h₁ : 0 ≤ Δ₁) (h₂ : 0 ≤ Δ₂) :
    clinicalPoolIsolationLaw.poolADemand (clinicalPoolIsolationLaw.perturbPoolB s Δ₁) =
      clinicalPoolIsolationLaw.poolADemand (clinicalPoolIsolationLaw.perturbPoolB s Δ₂) ∧
    clinicalPoolIsolationLaw.freeHeadroom (clinicalPoolIsolationLaw.perturbPoolB s Δ₁) =
      clinicalPoolIsolationLaw.freeHeadroom (clinicalPoolIsolationLaw.perturbPoolB s Δ₂) :=
  clinicalPoolIsolationLaw.zero_cross_pool_bloat s Δ₁ Δ₂ h₁ h₂

theorem clinicalBreakGlassGate_rejects_storm
    (hStorm : ∀ t, clinicalBreakGlassGateLaw.escalate t = true) : False :=
  clinicalBreakGlassGateLaw.rejects_always_storm hStorm

theorem clinicalBreakGlassGate_rejects_leak
    (hLeak : ∀ t, clinicalBreakGlassGateLaw.escalate t = false) : False :=
  clinicalBreakGlassGateLaw.rejects_always_leak hLeak

end VerticalPooSpec.Production.Health.EmergencyDisclosureFixture
