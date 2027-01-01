import VerticalPooSpec.Vertical.Health.Region.PackageMetadata

namespace VerticalPooSpec.HealthExample.PackageCheck

open VerticalPooSpec.Vertical.Health.Region.PackageMetadata

def check : IO Unit := do
  checkFile australia
    "VerticalPooSpec/Vertical/Health/Region/Packages/au-core-2.0.0.json"
  checkFile unitedStates
    "VerticalPooSpec/Vertical/Health/Region/Packages/us-core-9.0.0.json"
  IO.println "FHIR-PACKAGES-OK"

end VerticalPooSpec.HealthExample.PackageCheck

def main : IO Unit := VerticalPooSpec.HealthExample.PackageCheck.check
