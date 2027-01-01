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

/-!
Native compiled dispatcher for all conformance check scripts invoked by
`python/packages/testing/src/vertical_poo_py_test/checks.py`.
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
  | other => do
      IO.eprintln s!"unknown conformance check: {other}"
      pure 2
