import Tests.AgenticAI.Commerce.Presentation
import Tests.AgenticAI.Commerce.Acceptance
import Tests.AgenticAI.Commerce.Projection
import Examples.Governance.AuthorizationDelta
import Tests.Governance.AuthorizationDeltaOperational
import Tests.Governance.AuthorizationDeltaReasons
import Tests.Governance.AuthorizationDeltaEffectiveReasons
import Examples.Enterprise.Agent.Payment.JointRelease
import Examples.Enterprise.Agent.Payment.AuthorizationDelta
import Examples.Health.Pseudonymization.AuthorizationImpact
import Tests.Gateway.OAuthRefresh
import Tests.Gateway.Delta

/-!
Native compiled dispatcher for all conformance and gateway check scripts.
Eliminates repeated `lean --run` `.olean` load & bytecode interpretation overhead.
-/

def main (args : List String) : IO UInt32 :=
  match args with
  | ["agentic-ai-commerce-presentation"] => do
      IO.println VerticalPooSpec.AgenticAI.CommercePresentationTest.fixture.compress
      pure 0
  | ["agentic-ai-commerce-acceptance"] => do
      IO.println VerticalPooSpec.AgenticAI.CommerceAcceptanceTest.fixture.compress
      pure 0
  | ["agentic-ai-commerce-projection"] => do
      IO.println VerticalPooSpec.AgenticAI.CommerceProjectionTest.fixture.compress
      pure 0
  | ["authorization-delta"] => do
      IO.println (← VerticalPooSpec.TicketSharingDelta.run).compress
      pure 0
  | ["authorization-delta-operational"] => do
      IO.println (← VerticalPooSpec.AuthorizationDeltaOperationalTest.run).compress
      pure 0
  | ["authorization-delta-reasons"] => do
      IO.println (← VerticalPooSpec.AuthorizationDeltaReasonTest.run).compress
      pure 0
  | ["authorization-delta-effective-reasons"] => do
      IO.println (← VerticalPooSpec.AuthorizationDeltaEffectiveReasonTest.run).compress
      pure 0
  | ["payment-interaction"] => do
      IO.println (← VerticalPooSpec.AgentPaymentJointRelease.run).compress
      pure 0
  | ["payment-delta"] => do
      IO.println (← VerticalPooSpec.AgentPaymentDelta.run).compress
      pure 0
  | ["health-authorization-impact"] => do
      IO.println (← VerticalPooSpec.PseudonymizationExample.AuthorizationImpact.run).compress
      pure 0
  | ["gateway-recovery-trace"] => do
      unless Tests.Gateway.OAuthRefresh.recoveryPlanValidated do
        throw (IO.userError "OAuth recovery plan failed its typed Contract replay")
      IO.FS.writeFile ".lake/build/gateway-settled-late-plan.json"
        Tests.Gateway.SettledLatePlan.fixture.compress
      let profiles ← IO.ofExcept (Tests.Gateway.CurrentCommit.profiles.mapError IO.userError)
      IO.FS.writeFile ".lake/build/gateway-current-commit-profiles.json" profiles.compress
      IO.FS.writeFile ".lake/build/gateway-payment-crash-plan.json"
        Tests.Gateway.CurrentCommit.paymentCrashPlan.compress
      IO.FS.writeFile ".lake/build/gateway-payment-concurrent-plan.json"
        Tests.Gateway.CurrentCommit.paymentConcurrentPlan.compress
      IO.FS.writeFile ".lake/build/gateway-payment-recrash-plan.json"
        Tests.Gateway.CurrentCommit.paymentRecrashPlan.compress
      (← IO.getStdout).putStrLn Tests.Gateway.RecoveryPlan.fixture.compress
      pure 0
  | ["gateway-delta"] => do
      Tests.Gateway.Delta.run
      pure 0
  | other => do
      IO.eprintln s!"unknown conformance check: {other}"
      pure 2
