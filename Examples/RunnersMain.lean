import Examples.Cloud.Pipeline.ReplayExport
import Examples.Cloud.Pipeline.DeploymentReplayExport
import Examples.Cloud.DataProtection.ReplayExport
import Examples.Cloud.DataProtection.GoogleSdpRelease
import Examples.Health.ModelStewardship.ReplayExport
import Examples.Enterprise.Agent.Session.AuthorizationTraceDelta
import Examples.Enterprise.Vehicle.Mission.MaintenanceComparison

/-!
Native compiled dispatcher for hot `Examples/` replay and manifest scripts.
Strictly preserves the `Examples/` layer boundary (zero `Tests/` imports).
-/

private def printJsonExcept (res : Except String Lean.Json) : IO UInt32 :=
  match res with
  | .ok json => do
      IO.println json.compress
      pure 0
  | .error msg => do
      IO.eprintln msg
      pure 1

def main (args : List String) : IO UInt32 :=
  match args with
  | ["cloud-pipeline-google-threat"] =>
      printJsonExcept (VerticalPooSpec.Cloud.Pipeline.GoogleThreatCase.manifest.bind (·.toJson))
  | ["cloud-pipeline-google-deployment"] =>
      printJsonExcept (VerticalPooSpec.Cloud.Pipeline.DeploymentCase.manifest.bind (·.toJson))
  | ["cloud-data-protection-replay"] =>
      printJsonExcept (VerticalPooSpec.Cloud.DataProtection.GoogleSdpRelease.manifest.bind (·.toJson))
  | ["cloud-data-protection-fixture"] => do
      IO.println VerticalPooSpec.Cloud.DataProtection.GoogleSdpRelease.selectedFixture.compress
      pure 0
  | ["health-model-stewardship"] =>
      printJsonExcept (VerticalPooSpec.ModelStewardshipExample.ReplayExport.manifest.bind (·.toJson))
  | ["agent-session-trace-delta"] => do
      IO.println (← VerticalPooSpec.BoundedSessionTraceDelta.run).compress
      pure 0
  | ["mission-maintenance-comparison"] =>
      printJsonExcept VerticalPooSpec.MaintenanceComparisonExample.manifest
  | _ => do
      IO.eprintln "usage: exampleRunnersNative <cloud-pipeline-google-threat|cloud-pipeline-google-deployment|cloud-data-protection-replay|cloud-data-protection-fixture|health-model-stewardship|agent-session-trace-delta|mission-maintenance-comparison>"
      pure 2
