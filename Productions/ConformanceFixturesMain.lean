import Productions.Data.StorageEffectFixture
import Productions.Data.ProtectedStorageFixture
import Productions.Data.StorageProfileMatrix
import Productions.Pseudonymization.TableBatchFixture
import VerticalPooSpec.Vertical.Health.Region.PackageMetadata

def emitFixture (name : String) : IO UInt32 :=
  match name with
  | "storage-effect-v1" => do
      IO.println VerticalPooSpec.Data.StorageEffectFixture.fixture.compress
      pure 0
  | "protected-storage-v1" => do
      IO.println VerticalPooSpec.Data.ProtectedStorageFixture.fixture.compress
      pure 0
  | "storage-profiles-v1" => do
      IO.println VerticalPooSpec.Data.StorageProfileMatrix.fixture.compress
      pure 0
  | "google-table-batch-v1" => do
      IO.println VerticalPooSpec.Pseudonymization.TableBatchFixture.fixture.compress
      pure 0
  | "health-fhir-packages" => do
      VerticalPooSpec.Vertical.Health.Region.PackageMetadata.checkFile
        VerticalPooSpec.Vertical.Health.Region.PackageMetadata.australia
        "VerticalPooSpec/Vertical/Health/Region/Packages/au-core-2.0.0.json"
      VerticalPooSpec.Vertical.Health.Region.PackageMetadata.checkFile
        VerticalPooSpec.Vertical.Health.Region.PackageMetadata.unitedStates
        "VerticalPooSpec/Vertical/Health/Region/Packages/us-core-9.0.0.json"
      IO.println "FHIR-PACKAGES-OK"
      pure 0
  | other => do
      IO.eprintln s!"unknown conformance fixture: {other}"
      pure 2

def main (args : List String) : IO UInt32 :=
  match args with
  | [name] => emitFixture name
  | _ => do
      IO.eprintln "usage: conformanceFixturesNative <storage-effect-v1|protected-storage-v1|storage-profiles-v1|google-table-batch-v1>"
      pure 2
