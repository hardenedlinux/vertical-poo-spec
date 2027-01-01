import Productions.Data.StorageEffectFixture
import Productions.Data.ProtectedStorageFixture
import Productions.Data.StorageProfileMatrix
import Productions.Pseudonymization.TableBatchFixture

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
  | other => do
      IO.eprintln s!"unknown conformance fixture: {other}"
      pure 2

def main (args : List String) : IO UInt32 :=
  match args with
  | [name] => emitFixture name
  | _ => do
      IO.eprintln "usage: conformanceFixturesNative <storage-effect-v1|protected-storage-v1|storage-profiles-v1|google-table-batch-v1>"
      pure 2
