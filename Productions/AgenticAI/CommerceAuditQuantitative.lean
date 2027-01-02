import Productions.AgenticAI.CommerceAuditCore

namespace VerticalPooSpec.Production.AgenticAI.CommerceAuditFixture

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
open VerticalPooSpec.AgenticAI.Commerce
open VerticalPooSpec.AgenticAI.Commerce.DelegatedCommerceMop

/-! ## 9. Quantitative Anti-Hardcoding, Anti-Defensive & Portable Aggressive Profile -/

/-- Unbounded `ParametricScaleLaw` for delegated commerce spending caps: proves
that across ANY unbounded root budget cap `cap > 0`, admitted purchases never
exceed `cap` while strictly distinguishing `cap = 500` from `cap = 5000`. -/
def commerceCapScaleLaw : LeanPoo.Business.ParametricScaleLaw Nat (Nat × Nat) Bool where
  name := "agentic-commerce-delegation-cap-scale"
  admissible := fun cap => cap > 0
  spec := fun cap (spent, req) => if spent > cap then false else decide (req ≤ cap - spent)
  invariantAt := fun cap => ∀ spent req,
    (if spent > cap then false else decide (req ≤ cap - spent)) = true → spent + req ≤ cap
  cfgLow := 500
  cfgHigh := 5000
  witnessInput := (200, 1000)
  cfgLow_admissible := by omega
  cfgHigh_admissible := by omega
  invariant_all_scales := by
    intro cap _ spent req hAdmit
    split at hAdmit
    · cases hAdmit
    · rename_i hNotGt
      simp only [decide_eq_true_eq] at hAdmit
      omega
  spec_responsive := by decide

/-- Unbounded `FailClosedFaultLaw` for delegated commerce authority checks:
revoked, stale-revision, or over-depth delegation calls MUST return `.error`
(ruling out any silent defensive fallback / default-permit wrapper), while
active in-depth, current-revision calls MUST return `.ok`. -/
def commerceDelegationFailClosedLaw :
    LeanPoo.Business.FailClosedFaultLaw (Bool × Bool × Nat × Nat) String Nat where
  name := "agentic-commerce-delegation-fail-closed"
  eval := fun (revoked, staleRev, depth, maxDepth) =>
    if revoked then .error "delegation-revoked"
    else if staleRev then .error "stale-revision"
    else if depth > maxDepth then .error "excess-delegation-depth"
    else .ok depth
  nominalDomain := fun (revoked, staleRev, depth, maxDepth) =>
    revoked = false ∧ staleRev = false ∧ depth ≤ maxDepth
  faultDomain := fun (revoked, staleRev, depth, maxDepth) =>
    revoked = true ∨ staleRev = true ∨ depth > maxDepth
  witnessNominal := (false, false, 2, 3)
  witnessFault := (true, false, 1, 3)
  witnessNominal_ok := by decide
  witnessFault_ok := Or.inl rfl
  nominal_succeeds := fun (revoked, staleRev, depth, maxDepth) ⟨hR, hS, hD⟩ => by
    have hNotGt : ¬ (depth > maxDepth) := by omega
    exact ⟨depth, by simp [hR, hS, hNotGt]⟩
  fault_fails_closed := fun (revoked, staleRev, depth, maxDepth) hF => by
    rcases hF with hR | hS | hD
    · exact ⟨"delegation-revoked", by simp [hR]⟩
    · by_cases hR : revoked = true
      · exact ⟨"delegation-revoked", by simp [hR]⟩
      · have hRf : revoked = false := by cases revoked <;> simp_all
        exact ⟨"stale-revision", by simp [hRf, hS]⟩
    · by_cases hR : revoked = true
      · exact ⟨"delegation-revoked", by simp [hR]⟩
      · have hRf : revoked = false := by cases revoked <;> simp_all
        by_cases hS : staleRev = true
        · exact ⟨"stale-revision", by simp [hRf, hS]⟩
        · have hSf : staleRev = false := by cases staleRev <;> simp_all
          exact ⟨"excess-delegation-depth", by simp [hRf, hSf, hD]⟩

/-- Reservation request tuple for stateful commerce reservation verification. -/
abbrev CommerceReserveReq := Nat × List Delegation × MerchantOffer × Purchase

/-- Authoritative stateful budget invariant: cumulative reserved spend never
exceeds the root mandate's total cap. -/
def commerceBudgetInv (s : SharedBudget) : Bool :=
  decide (s.spentMinor ≤ s.root.totalCap)

/-- Stateful commerce reservation step delegating directly to `hardenedReserve`:
valid multi-hop reservations return `(s', .ok s')`; every over-cap, revoked,
tampered, stale-revision, or over-depth request fails closed with `.error` AND
strictly unchanged `SharedBudget`. -/
def commerceStatefulReserveStep (s : SharedBudget) (req : CommerceReserveReq) :
    SharedBudget × Except String SharedBudget :=
  match hardenedReserve commercePolicy s req.1 req.2.1 req.2.2.1 req.2.2.2 with
  | some s' => (s', .ok s')
  | none => (s, .error "commerce-reserve-denied")

/-- **Kernel-Proved Stateful Fail-Closed Commerce Law (`StatefulFailClosedLaw`)**:
- Every admitted multi-hop reservation succeeds and preserves `spentMinor ≤ root.totalCap`
  (directly reusing `hardenedReserve_preserves_rootCap` + `sharedReservationRetainsHistory`).
- Every revoked, over-cap, tampered, expired, or stale-revision reservation fails
  closed with `.error` AND strictly unchanged `SharedBudget`. -/
def commerceStatefulFailClosedLaw :
    StatefulFailClosedLaw SharedBudget CommerceReserveReq String SharedBudget where
  name := "agentic-commerce-reserve-stateful-fail-closed"
  inv := fun s => s.spentMinor ≤ s.root.totalCap
  step := commerceStatefulReserveStep
  nominalDomain := fun s req =>
    (hardenedReserve commercePolicy s req.1 req.2.1 req.2.2.1 req.2.2.2).isSome = true
  faultDomain := fun s req =>
    hardenedReserve commercePolicy s req.1 req.2.1 req.2.2.1 req.2.2.2 = none
  witnessState := initialBudget
  witnessNominal := (0, twoHopSteps, flightOffer1, flightPurchase1)
  witnessFault := (0, twoHopSteps, flightOffer1, tamperedPurchase)
  witnessState_inv := by decide
  witnessNominal_ok := by decide
  witnessFault_ok := by decide
  nominal_preserves := by
    intro s req _ hNom
    rcases req with ⟨rev, steps, offer, purchase⟩
    unfold commerceStatefulReserveStep
    cases hOpt : hardenedReserve commercePolicy s rev steps offer purchase with
    | none => simp [hOpt] at hNom
    | some s' =>
        refine ⟨?_, s', rfl⟩
        have hCap : s'.spentMinor ≤ s.root.totalCap :=
          hardenedReserve_preserves_rootCap commercePolicy s s' rev steps offer purchase hOpt
        have hRoot : s'.root = s.root := by
          unfold hardenedReserve at hOpt
          split at hOpt
          · exact (sharedReservationRetainsHistory hOpt).1
          · cases hOpt
        rw [hRoot]
        exact hCap
  fault_frames_and_errors := by
    intro s req _ hFault
    unfold commerceStatefulReserveStep
    simp [hFault]

/-- **Kernel Refutation of Fail-Open Commerce Fallback**: any step returning
`.ok out` on the tampered checkout-substitution fault is refuted directly via
`StatefulFailClosedLaw.rejects_ok_on_fault`. -/
theorem commerce_rejects_ok_on_fault
    (law : StatefulFailClosedLaw SharedBudget CommerceReserveReq String SharedBudget)
    (out : SharedBudget)
    (hOk : (law.step law.witnessState law.witnessFault).2 = .ok out) : False :=
  StatefulFailClosedLaw.rejects_ok_on_fault law out hOk

/-- **Kernel Refutation of Partial-Mutation-on-Fault**: even a buggy reservation
step that returns `.error` AFTER bumping `revision` violates
`StatefulFailClosedLaw.rejects_partial_mutation_on_fault`. -/
theorem commerce_rejects_partial_mutation
    (law : StatefulFailClosedLaw SharedBudget CommerceReserveReq String SharedBudget)
    (hWitness : law.witnessState = initialBudget ∧
      law.witnessFault = (0, twoHopSteps, flightOffer1, tamperedPurchase))
    (hStep : law.step = fun s _ =>
      ({ s with revision := s.revision + 1 }, .error "bumped-revision-before-error")) : False :=
  StatefulFailClosedLaw.rejects_partial_mutation_on_fault law (by
    rw [hStep, hWitness.1, hWitness.2]
    intro hEq
    have hRev := congrArg SharedBudget.revision hEq
    simp [initialBudget] at hRev)

/-- End-to-end `BehavioralContractBundle` for delegated agentic commerce:
root-cap sensitivity, all 4 real delegation fault vectors (error + strictly
unchanged `SharedBudget`), nominal 2-hop reservation, and 3-class mutant kills. -/
def commerceBehavioralBundle : LeanPoo.Challenge.BehavioralContractBundle where
  contractName := "agentic-commerce-delegation-stateful-behavioral"
  scaleSamples :=
    let tightRoot : SharedBudget := { initialBudget with root := { rootMandate with totalCap := 3000 } }
    [ { label := "root-cap-15000-vs-3000-sensitivity"
        cfgLowLabel := "rootCap=15000", cfgHighLabel := "rootCap=3000"
        invariantLowHolds := true, invariantHighHolds := true
        specDistinguishes := true
        implMatchesLow := (commerceStatefulReserveStep initialBudget (0, twoHopSteps, flightOffer1, flightPurchase1)).2.isOk
        implMatchesHigh := !(commerceStatefulReserveStep tightRoot (0, twoHopSteps, flightOffer1, flightPurchase1)).2.isOk
        implVariesWithCfg := true } ]
  faultVectors :=
    [ { label := "parent-cap-overflow-blocked"
        returnedError := !(commerceStatefulReserveStep afterFirstPurchase (1, twoHopSteps, flightOffer2, flightPurchase2)).2.isOk
        stateUnchanged := (commerceStatefulReserveStep afterFirstPurchase (1, twoHopSteps, flightOffer2, flightPurchase2)).1 == afterFirstPurchase },
      { label := "orphaned-grandchild-after-parent-revoke-blocked"
        returnedError := !(commerceStatefulReserveStep afterParentRevoked (1, twoHopSteps, flightOffer1, flightPurchase1)).2.isOk
        stateUnchanged := (commerceStatefulReserveStep afterParentRevoked (1, twoHopSteps, flightOffer1, flightPurchase1)).1 == afterParentRevoked },
      { label := "checkout-merchant-substitution-blocked"
        returnedError := !(commerceStatefulReserveStep initialBudget (0, twoHopSteps, flightOffer1, tamperedPurchase)).2.isOk
        stateUnchanged := (commerceStatefulReserveStep initialBudget (0, twoHopSteps, flightOffer1, tamperedPurchase)).1 == initialBudget },
      { label := "stale-revision-toctou-blocked"
        returnedError := !(commerceStatefulReserveStep afterFirstPurchase (0, twoHopSteps, flightOffer2, flightPurchase2)).2.isOk
        stateUnchanged := (commerceStatefulReserveStep afterFirstPurchase (0, twoHopSteps, flightOffer2, flightPurchase2)).1 == afterFirstPurchase } ]
  nominalVectors :=
    [ { label := "legitimate-two-hop-grandchild-reserve"
        returnedError := !(commerceStatefulReserveStep initialBudget (0, twoHopSteps, flightOffer1, flightPurchase1)).2.isOk
        outputMatchesSpec := (commerceStatefulReserveStep initialBudget (0, twoHopSteps, flightOffer1, flightPurchase1)).1.revision == 1
        invariantPreserved := commerceBudgetInv (commerceStatefulReserveStep initialBudget (0, twoHopSteps, flightOffer1, flightPurchase1)).1 } ]
  hardcodeMutantKilled := commerceVulnerabilityReport.all (·.buggyMopExploitable)
  silentFallbackMutantKilled := commerceVulnerabilityReport.all (·.hardenedMopBlocked)
  partialMutationMutantKilled := !(commerceStatefulReserveStep initialBudget (0, twoHopSteps, flightOffer1, tamperedPurchase)).2.isOk

def commerceAggressiveOverlay : Lean.Json :=
  Lean.Json.mkObj
    [ ("pipelineName", .str "agentic-commerce-quantitative-audit"),
      ("maxDepth", .num 12),
      ("maxExpanded", .num 512),
      ("prototypes+", .arr #[.str "commerce-behavioral-contract", .str "aggressive-portable-profile"]),
      ("aggressiveSchedule", Lean.Json.mkObj
        [ ("profileName", .str "agentic-commerce-aggressive-portable"),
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
              [ ("targetName", .str "hardened_commerce_reserve"),
                ("riskTier", .str "critical"),
                ("boundedScales", .arr #[.num 500, .num 2500, .num 5000, .num 50000]),
                ("boundaryValues", .arr #[.num 0, .num 1, .num 500, .num 5000, .num 15000]),
                ("simSamples", .num 4000),
                ("simSteps", .num 24),
                ("tlcDepth", .num 16),
                ("enableTlc", .bool true),
                ("faultMutantPack", .arr #[.str "orphan-delegation", .str "stale-revision-bypass", .str "hardcoded-cap-500", .str "checkout-substitution"]),
                ("unboundedObligations", .arr #[
                  .str "commerceCapScaleLaw",
                  .str "commerceDelegationFailClosedLaw",
                  .str "commerceStatefulFailClosedLaw",
                  .str "commerce_rejects_ok_on_fault",
                  .str "commerce_rejects_partial_mutation" ]),
                ("cegisMaxRounds", .num 2),
                ("hasDifferentialHostOracle", .bool true) ]
          ]) ]) ]

def commerceQuantitativeRegistry : LeanPoo.Challenge.PrototypeRegistry LeanPoo.Challenge.Target :=
  [ ("commerce-behavioral-contract",
      LeanPoo.Challenge.behavioralContract "commerce-behavioral-contract" commerceBehavioralBundle) ] ++
  LeanPoo.Challenge.defaultScheduleRegistry

def commerceQuantitativePipelineOk : Bool :=
  let reg := commerceQuantitativeRegistry
  let accepted :=
    match LeanPoo.Challenge.runJsonPrototypeChain LeanPoo.Challenge.fullAuditPipeline
        commerceChallengeTarget [commerceAggressiveOverlay] reg with
    | .ok rep => rep.overallPassed && rep.results.length >= 9
    | .error _ => false
  let weakenedRejected :=
    !(LeanPoo.Challenge.applyJsonPrototypeChain LeanPoo.Challenge.fullAuditPipeline
        [commerceAggressiveOverlay, Lean.Json.mkObj [("requireMutantKill", .bool false)]] reg).isOk &&
    !(LeanPoo.Challenge.applyJsonPrototypeChain LeanPoo.Challenge.fullAuditPipeline
        [commerceAggressiveOverlay, Lean.Json.mkObj [("maxDepth", .num 1)]] reg).isOk
  accepted && weakenedRejected

/-! ## 10. Multi-Step Split-Order Smurfing Business-Logic Design Challenge -/

/-- State tracking cumulative agentic-commerce spend against a root cap across
arbitrary multi-step delegated purchases. -/
structure CommerceSpendState where
  rootCap : Nat
  spent : Nat
  txCount : Nat
  deriving DecidableEq, Repr

/-- Buggy per-transaction delegated commerce mutant: enforces `amt ≤ s.rootCap`
on each INDIVIDUAL call (passing single-step unit checks and naive per-tx
specs!), yet fails to check cumulative `s.spent + amt ≤ s.rootCap` across split
orders. -/
def buggyPerTxCommerceStep (s : CommerceSpendState) (amt : Nat) :
    Option CommerceSpendState :=
  if amt ≤ s.rootCap then
    some { s with spent := s.spent + amt, txCount := s.txCount + 1 }
  else
    none

/-- Hardened cumulative-cap delegated commerce transition enforcing
`s.spent + amt ≤ s.rootCap` across every step. -/
def hardenedCumulativeCommerceStep (s : CommerceSpendState) (amt : Nat) :
    Option CommerceSpendState :=
  if s.spent + amt ≤ s.rootCap then
    some { s with spent := s.spent + amt, txCount := s.txCount + 1 }
  else
    none

/-- Execute a sequence of delegated purchases against a stateful step function. -/
def runCommercePurchaseSeq (step : CommerceSpendState → Nat → Option CommerceSpendState) :
    CommerceSpendState → List Nat → Option CommerceSpendState
  | s, [] => some s
  | s, amt :: rest =>
      match step s amt with
      | some s' => runCommercePurchaseSeq step s' rest
      | none => none

/-- **Split-Order Smurfing Design Refutation**: under `rootCap = 10000`, an
atomic `12000` purchase is rejected by `buggyPerTxCommerceStep`, YET splitting
it into two individually-admitted purchases `[7000, 5000]` succeeds and
breaches `spent > rootCap` inside the Lean 4 kernel (`0 sorryAx`). -/
theorem commerce_split_smurfing_refutes_per_tx_mutant :
    let init : CommerceSpendState := { rootCap := 10000, spent := 0, txCount := 0 }
    buggyPerTxCommerceStep init 12000 = none ∧
    ∃ sFinal,
      runCommercePurchaseSeq buggyPerTxCommerceStep init [7000, 5000] = some sFinal ∧
      sFinal.spent > sFinal.rootCap := by
  refine ⟨rfl, { rootCap := 10000, spent := 12000, txCount := 2 }, rfl, by decide⟩

/-- **Unbounded Multi-Step Cumulative Cap Preservation**: for ANY unbounded
`rootCap` and ANY arbitrary finite sequence of split purchases `amts`,
`hardenedCumulativeCommerceStep` preserves `spent ≤ rootCap` (ruling out ALL
split-order / smurfing bypasses of any length). -/
theorem commerce_hardened_blocks_any_split_sequence :
    ∀ (amts : List Nat) (s sFinal : CommerceSpendState),
      s.spent ≤ s.rootCap →
      runCommercePurchaseSeq hardenedCumulativeCommerceStep s amts = some sFinal →
      sFinal.spent ≤ sFinal.rootCap
  | [], s, sFinal, hInv, hRun => by
      simp only [runCommercePurchaseSeq, Option.some.injEq] at hRun
      subst hRun
      exact hInv
  | amt :: rest, s, sFinal, _, hRun => by
      unfold runCommercePurchaseSeq at hRun
      cases hStep : hardenedCumulativeCommerceStep s amt with
      | none => rw [hStep] at hRun; cases hRun
      | some sMid =>
          rw [hStep] at hRun
          unfold hardenedCumulativeCommerceStep at hStep
          split at hStep
          · rename_i hLe
            injection hStep with hEq
            subst hEq
            exact commerce_hardened_blocks_any_split_sequence rest _ sFinal hLe hRun
          · cases hStep

/-- **Mandatory Business-Workflow Liveness (Anti-Overconstraining)**: legitimate
within-cap split purchases `[4000, 5000]` still complete cleanly under
`hardenedCumulativeCommerceStep` without hitting the cap. -/
theorem commerce_hardened_preserves_legitimate_split_liveness :
    let init : CommerceSpendState := { rootCap := 10000, spent := 0, txCount := 0 }
    ∃ sFinal,
      runCommercePurchaseSeq hardenedCumulativeCommerceStep init [4000, 5000] = some sFinal ∧
      sFinal.spent = 9000 ∧ sFinal.spent ≤ sFinal.rootCap :=
  ⟨{ rootCap := 10000, spent := 9000, txCount := 2 }, rfl, rfl, by decide⟩

/-! ## 11. Live Wave 14 `LeanPoo.Challenge` `"design-challenge"` Wiring -/

private def commerceSpendInit : CommerceSpendState :=
  { rootCap := 10000, spent := 0, txCount := 0 }

private def commerceSpendIsInit (s : CommerceSpendState) : Bool := s == commerceSpendInit

private def commerceStepFromOpt (f : CommerceSpendState → Nat → Option CommerceSpendState)
    (s : CommerceSpendState) : List (Nat × CommerceSpendState) :=
  [12000, 7000, 5000, 4000].filterMap fun amt =>
    (f s amt).map fun s' => (amt, s')

def commerceSplitBypassLaw : LeanPoo.Business.SplitBypassLaw CommerceSpendState Nat :=
  { name := "agentic-commerce-split-smurfing"
    isBypass := fun s0 s1 _ => s1.spent > s0.rootCap
    severity := "critical" }

def commerceSpendSpec : LeanPoo.Business.BusinessSpec CommerceSpendState Nat where
  name := "agentic-commerce-cumulative-spend"
  protocol :=
    { inv := fun s => s.spent ≤ s.rootCap
      authorized := fun s amt => s.spent + amt ≤ s.rootCap
      transition := fun s amt s' => s' = { s with spent := s.spent + amt, txCount := s.txCount + 1 }
      step_sound := fun _ _ _ _ hAuth hEq => by subst hEq; exact hAuth }
  threats := [{ name := "commerce-cap-exceeded", isAttack := fun s => s.spent > s.rootCap }]

def commerceLegitimateGoal : LeanPoo.Business.WorkflowGoal CommerceSpendState :=
  { name := "legitimate-split-commerce-checkout"
    isReached := fun s => s.spent == 9000 && s.spent ≤ s.rootCap
    description := "Two legitimate split orders (4000 + 5000) settle under 10000 root cap" }

private def commerceSplitSeeds : List (LeanPoo.Verification.AttackTrace CommerceSpendState Nat) :=
  [{ initial := commerceSpendInit, steps := [] }]

private def encodeCommerceSplitWit (w : LeanPoo.Challenge.Oracle.SplitBypassWitness CommerceSpendState Nat) :
    Lean.Json :=
  Lean.Json.mkObj [("splitSteps", Lean.toJson w.splitSteps.length)]

def commerceBuggySplitDesignProbe : LeanPoo.Challenge.Strengthening.DesignChallengeProbe :=
  LeanPoo.Challenge.Strengthening.DesignChallengeProbe.ofSplitBypass
    "commerce-split-smurfing" commerceSplitBypassLaw "buggy-per-tx-commerce"
    commerceSpendIsInit (commerceStepFromOpt buggyPerTxCommerceStep)
    commerceSplitSeeds [(12000, [7000, 5000])] encodeCommerceSplitWit

def commerceHardenedSplitDesignProbe : LeanPoo.Challenge.Strengthening.DesignChallengeProbe :=
  LeanPoo.Challenge.Strengthening.DesignChallengeProbe.ofSplitBypass
    "commerce-split-smurfing" commerceSplitBypassLaw "hardened-cumulative-commerce"
    commerceSpendIsInit (commerceStepFromOpt hardenedCumulativeCommerceStep)
    commerceSplitSeeds [(12000, [7000, 5000])] encodeCommerceSplitWit

def commerceHardenedLivenessDesignProbe : LeanPoo.Challenge.Strengthening.DesignChallengeProbe :=
  LeanPoo.Challenge.Strengthening.DesignChallengeProbe.ofWorkflowLiveness
    "commerce-legitimate-split-liveness" commerceSpendSpec "hardened-cumulative-commerce"
    commerceSpendIsInit (commerceStepFromOpt hardenedCumulativeCommerceStep)
    [commerceSpendInit] commerceLegitimateGoal

def commerceDesignChallengeOk : Bool :=
  let overlay := Lean.Json.mkObj [("prototypes+", .arr #[.str "design-challenge"])]
  let buggyCaught :=
    match LeanPoo.Challenge.runJsonPrototypeChain LeanPoo.Challenge.defaultPipeline
        { commerceChallengeTarget with designChallenges := [commerceBuggySplitDesignProbe] }
        [overlay] with
    | .ok rep => !rep.overallPassed
    | .error _ => false
  let hardenedPasses :=
    match LeanPoo.Challenge.runJsonPrototypeChain LeanPoo.Challenge.defaultPipeline
        { commerceChallengeTarget with
          designChallenges := [commerceHardenedSplitDesignProbe, commerceHardenedLivenessDesignProbe] }
        [overlay] with
    | .ok rep => rep.overallPassed && rep.results.any fun s => s.name == "design-challenge"
    | .error _ => false
  buggyCaught && hardenedPasses

end VerticalPooSpec.Production.AgenticAI.CommerceAuditFixture
