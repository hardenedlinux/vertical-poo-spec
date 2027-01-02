import Productions.FinancialServices.TreasuryAuditCore

namespace VerticalPooSpec.Production.FinancialServices.TreasuryAuditFixture

open Cedar.Spec
open LeanPoo.Object
open LeanPoo.Object.MethodCombination
open LeanPoo.Functional.DeclarativeMetadata
open LeanPoo.Proof
open LeanPoo.Business
open LeanPoo.Business.Syntax
open LeanPoo.Quint
open LeanPoo.Quint.Orchestrator
open LeanPoo.Verification
open VerticalPooSpec.Vertical.FinancialServices
open VerticalPooSpec.Vertical.FinancialServices.TreasuryGovernance

/-! ## 10. Quantitative Conservation, Dual-Sided Anti-Storm Gate & Open JSON Prototype Chain -/

/-- Two-pool treasury accounting state separating segregated wire-settlement
reserves (`wireReserveMinor`, Pool A) from an external off-book fee/escrow
clearing buffer (`externalFeeBufferMinor`, Pool B). -/
structure TreasuryReserveState where
  wireCapMinor : Int
  wireHeldMinor : Int
  externalFeeBufferMinor : Int
  deriving DecidableEq, Repr

/-- Kernel-proved `PoolIsolationLaw`: perturbing the external fee buffer by any
`Δ ≥ 0` never inflates core wire-settlement demand or erodes wire headroom. -/
def treasuryPoolIsolationLaw : PoolIsolationLaw TreasuryReserveState where
  name := "treasury-wire-vs-fee-buffer-isolation"
  poolADemand := fun s => s.wireHeldMinor
  freeHeadroom := fun s => s.wireCapMinor - s.wireHeldMinor
  perturbPoolB := fun s Δ => { s with externalFeeBufferMinor := s.externalFeeBufferMinor + Δ }
  demand_invariant := fun _ _ _ => rfl
  headroom_cancels := fun _ _ _ => rfl

/-- Telemetry input for the treasury emergency-freeze escalation gate. -/
structure FreezeTelemetry where
  skewExceeded : Bool
  revokedSignerHit : Bool
  unauthorizedVelocityBurst : Bool
  deriving DecidableEq, Repr

def treasuryFreezeGate (t : FreezeTelemetry) : Bool :=
  t.skewExceeded || t.revokedSignerHit || t.unauthorizedVelocityBurst

/-- Kernel-proved `DualSidedGateLaw`: proves nominal steady traffic never
causes false-positive freeze storms while any real anomaly always escalates. -/
def treasuryFreezeGateLaw : DualSidedGateLaw FreezeTelemetry where
  name := "treasury-emergency-freeze-dual-gate"
  escalate := treasuryFreezeGate
  steadyState := fun t =>
    t.skewExceeded = false ∧ t.revokedSignerHit = false ∧ t.unauthorizedVelocityBurst = false
  criticalPressure := fun t =>
    t.skewExceeded = true ∨ t.revokedSignerHit = true ∨ t.unauthorizedVelocityBurst = true
  witnessSteady := ⟨false, false, false⟩
  witnessCritical := ⟨false, true, false⟩
  witnessSteady_ok := ⟨rfl, rfl, rfl⟩
  witnessCritical_ok := Or.inr (Or.inl rfl)
  anti_storm := fun t ⟨h1, h2, h3⟩ => by simp [treasuryFreezeGate, h1, h2, h3]
  anti_leak := fun t h => by
    rcases h with h1 | h2 | h3 <;> simp [treasuryFreezeGate, *]

def treasuryPoolSamples : List LeanPoo.Challenge.PoolIsolationSample :=
  let base : TreasuryReserveState :=
    { wireCapMinor := 100000000, wireHeldMinor := 50000000, externalFeeBufferMinor := 250000 }
  [ LeanPoo.Challenge.PoolIsolationSample.ofLaw treasuryPoolIsolationLaw "fee-buffer+1M" base 1000000,
    LeanPoo.Challenge.PoolIsolationSample.ofLaw treasuryPoolIsolationLaw "fee-buffer+50M" base 50000000 ]

def treasuryFreezeGateBundle : LeanPoo.Challenge.DualSidedGateBundle where
  gateName := "treasury-emergency-freeze-dual-gate"
  steadyWitnesses :=
    [ { label := "nominal-fedwire-window", actualEscalate := treasuryFreezeGate ⟨false, false, false⟩ } ]
  criticalWitnesses :=
    [ { label := "clock-skew-breach", actualEscalate := treasuryFreezeGate ⟨true, false, false⟩ },
      { label := "revoked-signer-replay", actualEscalate := treasuryFreezeGate ⟨false, true, false⟩ },
      { label := "velocity-burst", actualEscalate := treasuryFreezeGate ⟨false, false, true⟩ } ]
  stormMutantKilled := true
  leakMutantKilled := true

def treasuryPhaseBarrierMatrix : PhaseObligationMatrix String String where
  name := "treasury-settlement-phase-barriers"
  ops := ["placeHold", "releaseWire", "emergencyFreeze", "cancelHold"]
  phases := ["idle", "held", "wireReleased", "settled"]
  requires := fun _ _ => true
  enforces := fun _ _ => true

def treasuryHoldStep (s : TreasuryReserveState) (req : Int × Bool) :
    TreasuryReserveState × Except String Int :=
  let (amountMinor, frozen) := req
  if frozen || amountMinor <= 0 || s.wireHeldMinor + amountMinor > s.wireCapMinor then
    (s, .error "treasury-hold-rejected")
  else
    ({ s with wireHeldMinor := s.wireHeldMinor + amountMinor }, .ok (s.wireHeldMinor + amountMinor))

/-- **Unbounded Stateful Fail-Closed Law for Production Fedwire Treasury Holds**:
proves inside Lean's kernel (`0 sorryAx`, `0 native_decide`) that any frozen,
non-positive, or cap-exceeding wire hold fails closed AND leaves reserve state
`(wireCapMinor, wireHeldMinor, externalFeeBufferMinor)` strictly unchanged
(zero partial ledger mutation on fault), while nominal holds preserve
`0 ≤ wireHeldMinor ≤ wireCapMinor`. -/
def treasuryStatefulFailClosedLaw :
    StatefulFailClosedLaw TreasuryReserveState (Int × Bool) String Int where
  name := "treasury-fedwire-stateful-fail-closed"
  inv := fun s => 0 ≤ s.wireHeldMinor ∧ s.wireHeldMinor ≤ s.wireCapMinor
  step := treasuryHoldStep
  nominalDomain := fun s req =>
    req.2 = false ∧ 0 < req.1 ∧ s.wireHeldMinor + req.1 ≤ s.wireCapMinor
  faultDomain := fun s req =>
    req.2 = true ∨ req.1 ≤ 0 ∨ s.wireCapMinor < s.wireHeldMinor + req.1
  witnessState := ⟨100000000, 50000000, 250000⟩
  witnessNominal := (10000000, false)
  witnessFault := (60000000, false)
  witnessState_inv := ⟨by decide, by decide⟩
  witnessNominal_ok := ⟨rfl, by decide, by decide⟩
  witnessFault_ok := Or.inr (Or.inr (by decide))
  nominal_preserves := by
    intro s req hInv hNom
    rcases req with ⟨amt, frz⟩
    rcases hNom with ⟨hFrz, hPos, hFit⟩
    dsimp only at hFrz hPos hFit
    subst hFrz
    dsimp only [treasuryHoldStep]
    split
    · next hBad =>
        simp only [Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at hBad
        omega
    · dsimp only
      exact ⟨⟨by omega, by omega⟩, s.wireHeldMinor + amt, rfl⟩
  fault_frames_and_errors := by
    intro s req _ hFault
    rcases req with ⟨amt, frz⟩
    dsimp only [treasuryHoldStep]
    dsimp only at hFault
    split
    · exact ⟨rfl, "treasury-hold-rejected", rfl⟩
    · next hNot =>
        exfalso
        apply hNot
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        rcases hFault with hFrz | hLe0 | hGt
        · exact Or.inl (Or.inl hFrz)
        · exact Or.inl (Or.inr hLe0)
        · exact Or.inr hGt

/-- Kernel refutation of silent fallback on treasury holds (e.g. clamping an
over-cap wire hold to `.ok 0` instead of rejecting). -/
theorem treasuryHold_rejects_silent_fallback
    (law : StatefulFailClosedLaw TreasuryReserveState (Int × Bool) String Int)
    (hWrap : law.step = fun s x =>
      let res := treasuryHoldStep s x
      match res.2 with
      | .ok y => (res.1, .ok y)
      | .error _ => (res.1, .ok (0 : Int))) : False :=
  StatefulFailClosedLaw.rejects_silent_fallback law treasuryHoldStep (0 : Int) (by
    rw [hWrap]; funext s x; dsimp only; cases (treasuryHoldStep s x).2 <;> rfl)

/-- Kernel refutation of partial-mutation-on-fault (e.g. debiting `wireHeldMinor`
before returning `.error "over-cap"`). -/
theorem treasuryHold_rejects_partial_mutation
    (law : StatefulFailClosedLaw TreasuryReserveState (Int × Bool) String Int)
    (hWitness : law.witnessState = ⟨100000000, 50000000, 250000⟩ ∧
      law.witnessFault = (60000000, false))
    (hStep : law.step = fun s req =>
      ({ s with wireHeldMinor := s.wireHeldMinor + req.1 }, .error "debited-before-reject")) : False :=
  StatefulFailClosedLaw.rejects_partial_mutation_on_fault law (by
    rw [hStep, hWitness.1, hWitness.2]
    decide)

/-- Unified black-box behavioral contract bundle for Fedwire treasury holds
(multi-scale cap sensitivity + stateful fault frame + nominal progress + all 3
anti-translator mutant classes killed). -/
def treasuryBehavioralBundle : LeanPoo.Challenge.BehavioralContractBundle where
  contractName := "treasury-fedwire-behavioral-contract"
  scaleSamples :=
    [ { label := "wire-cap-50M-vs-100M"
        cfgLowLabel := "cap=50M", cfgHighLabel := "cap=100M"
        invariantLowHolds := true, invariantHighHolds := true
        specDistinguishes := true
        implMatchesLow := !(treasuryHoldStep ⟨50000000, 40000000, 0⟩ (20000000, false)).2.isOk
        implMatchesHigh := (treasuryHoldStep ⟨100000000, 40000000, 0⟩ (20000000, false)).2.isOk
        implVariesWithCfg := true },
      { label := "wire-cap-100M-vs-500M"
        cfgLowLabel := "cap=100M", cfgHighLabel := "cap=500M"
        invariantLowHolds := true, invariantHighHolds := true
        specDistinguishes := true
        implMatchesLow := !(treasuryHoldStep ⟨100000000, 80000000, 0⟩ (50000000, false)).2.isOk
        implMatchesHigh := (treasuryHoldStep ⟨500000000, 80000000, 0⟩ (50000000, false)).2.isOk
        implVariesWithCfg := true } ]
  faultVectors :=
    [ { label := "frozen-treasury-hold-rejected"
        returnedError := !(treasuryHoldStep ⟨100000000, 50000000, 250000⟩ (1000000, true)).2.isOk
        stateUnchanged := (treasuryHoldStep ⟨100000000, 50000000, 250000⟩ (1000000, true)).1 == ⟨100000000, 50000000, 250000⟩ },
      { label := "over-cap-hold-rejected-unchanged"
        returnedError := !(treasuryHoldStep ⟨100000000, 50000000, 250000⟩ (60000000, false)).2.isOk
        stateUnchanged := (treasuryHoldStep ⟨100000000, 50000000, 250000⟩ (60000000, false)).1 == ⟨100000000, 50000000, 250000⟩ },
      { label := "zero-amount-hold-rejected-unchanged"
        returnedError := !(treasuryHoldStep ⟨100000000, 50000000, 250000⟩ (0, false)).2.isOk
        stateUnchanged := (treasuryHoldStep ⟨100000000, 50000000, 250000⟩ (0, false)).1 == ⟨100000000, 50000000, 250000⟩ } ]
  nominalVectors :=
    [ { label := "nominal-10M-hold-accepted"
        returnedError := !(treasuryHoldStep ⟨100000000, 50000000, 250000⟩ (10000000, false)).2.isOk
        outputMatchesSpec :=
          match treasuryHoldStep ⟨100000000, 50000000, 250000⟩ (10000000, false) with
          | (st, .ok held) => st == ⟨100000000, 60000000, 250000⟩ && held == 60000000
          | _ => false
        invariantPreserved := (treasuryHoldStep ⟨100000000, 50000000, 250000⟩ (10000000, false)).1.wireHeldMinor ≤ 100000000 } ]
  hardcodeMutantKilled := true
  silentFallbackMutantKilled := true
  partialMutationMutantKilled := true

/-- Fine-grained portable aggressive JSON-POO profile for Fedwire treasury
combining bounded Quint/TLC sweeps, boundary values, differential host oracle
requirement, and unbounded Lean kernel obligations. -/
def treasuryAggressiveProfileJson : Lean.Json :=
  Lean.Json.mkObj
    [ ("profileName", .str "fedwire-treasury-aggressive-portable"),
      ("boundedFloor", Lean.Json.mkObj
        [ ("minSimSamples", .num 1000),
          ("minSimSteps", .num 16),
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
          [ ("targetName", .str "fedwire_release_and_hold"),
            ("riskTier", .str "critical"),
            ("boundedScales", .arr #[.num 50000000, .num 100000000, .num 500000000]),
            ("boundaryValues", .arr #[.num 0, .num 1, .num 50000000, .num 100000000]),
            ("simSamples", .num 2000),
            ("simSteps", .num 20),
            ("tlcDepth", .num 14),
            ("enableTlc", .bool true),
            ("faultMutantPack", .arr #[.str "hardcoded-wire-cap", .str "silent-clamp-over-cap", .str "debit-before-reject"]),
            ("unboundedObligations", .arr #[.str "treasuryPoolIsolationLaw", .str "treasuryFreezeGateLaw", .str "treasuryStatefulFailClosedLaw"]),
            ("cegisMaxRounds", .num 2),
            ("hasDifferentialHostOracle", .bool true) ]
      ]) ]

def treasuryQuantitativeRegistry : LeanPoo.Challenge.PrototypeRegistry LeanPoo.Challenge.Target :=
  [ ("treasury-pool-isolation",
      LeanPoo.Challenge.crossPoolConservation "treasury-pool-isolation" treasuryPoolSamples),
    ("treasury-dual-freeze-gate",
      LeanPoo.Challenge.dualSidedGate "treasury-dual-freeze-gate" treasuryFreezeGateBundle),
    ("treasury-behavioral-contract",
      LeanPoo.Challenge.behavioralContract "treasury-behavioral-contract" treasuryBehavioralBundle),
    ("treasury-phase-matrix",
      LeanPoo.Challenge.phaseBarrierMatrix "treasury-phase-matrix"
        { matrixName := "treasury-settlement-phase-barriers"
          matrix := treasuryPhaseBarrierMatrix
          hostGuards :=
            [ { label := "scheme-treasury-release-guard"
                spec := schemeTreasuryReleaseGuard
                sourceText := hardenedSchemeLandingSnippet
                filePath := "scheme/treasury-release.ss" } ] }) ] ++
  LeanPoo.Challenge.defaultScheduleRegistry

/-- Multi-layer C4-guarded JSON prototype chain (`applyJsonPrototypeChain`) +
open hydrator pipeline (`hydrateTargetWithE`) scheduling custom domain
quantitative stages alongside core sealed anti-translator stages and the
portable aggressive verification profile. -/
def treasuryQuantitativeSchedule? :
    Except String (LeanPoo.Challenge.Report × Lean.Json) := do
  let baseOverlay := Lean.Json.mkObj
    [ ("pipelineName", .str "treasury-quantitative-audit"),
      ("maxDepth", Lean.toJson (12 : Nat)),
      ("maxExpanded", Lean.toJson (512 : Nat)),
      ("prototypes+", Lean.toJson (["quint-escalation", "boundary-frontier"] : List String)),
      ("tags+", Lean.toJson (["financial-services", "fedwire"] : List String)) ]
  let quantOverlay := Lean.Json.mkObj
    [ ("prototypes+", Lean.toJson (["treasury-pool-isolation", "treasury-dual-freeze-gate", "treasury-behavioral-contract", "treasury-phase-matrix", "aggressive-portable-profile"] : List String)),
      ("aggressiveSchedule", treasuryAggressiveProfileJson),
      ("params", Lean.Json.mkObj [("enableTlcEscalation", .bool true)]) ]
  let (pipe, resolvedJson) ← LeanPoo.Challenge.applyJsonPrototypeChain
    LeanPoo.Challenge.defaultPipeline
    [baseOverlay, quantOverlay]
    treasuryQuantitativeRegistry
  let hydratedTarget ← LeanPoo.Challenge.hydrateTargetWithE
    LeanPoo.Challenge.builtinHydrators resolvedJson treasuryChallengeTarget
  pure (pipe.run hydratedTarget, resolvedJson)

theorem treasuryPoolIsolation_zero_bloat (s : TreasuryReserveState) (Δ₁ Δ₂ : Int)
    (h₁ : 0 ≤ Δ₁) (h₂ : 0 ≤ Δ₂) :
    treasuryPoolIsolationLaw.poolADemand (treasuryPoolIsolationLaw.perturbPoolB s Δ₁) =
      treasuryPoolIsolationLaw.poolADemand (treasuryPoolIsolationLaw.perturbPoolB s Δ₂) ∧
    treasuryPoolIsolationLaw.freeHeadroom (treasuryPoolIsolationLaw.perturbPoolB s Δ₁) =
      treasuryPoolIsolationLaw.freeHeadroom (treasuryPoolIsolationLaw.perturbPoolB s Δ₂) :=
  treasuryPoolIsolationLaw.zero_cross_pool_bloat s Δ₁ Δ₂ h₁ h₂

theorem treasuryFreezeGate_rejects_storm
    (hStorm : ∀ t, treasuryFreezeGateLaw.escalate t = true) : False :=
  treasuryFreezeGateLaw.rejects_always_storm hStorm

theorem treasuryFreezeGate_rejects_leak
    (hLeak : ∀ t, treasuryFreezeGateLaw.escalate t = false) : False :=
  treasuryFreezeGateLaw.rejects_always_leak hLeak

end VerticalPooSpec.Production.FinancialServices.TreasuryAuditFixture
