import Examples.Cloud.DataProtection.ReplayExport

def main : IO Unit := do
  match VerticalPooSpec.Cloud.DataProtection.GoogleSdpRelease.manifest.bind (·.toJson) with
  | .ok value => IO.println value.compress
  | .error error => throw <| IO.userError error
