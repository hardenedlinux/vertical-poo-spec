import Productions.Pseudonymization.TableBatchFixture

namespace VerticalPooSpec.Pseudonymization.TableBatchTests

open VerticalPooSpec.Pseudonymization.TableBatchFixture

theorem exactBatchDecisions :
    (cases.filter fun (_, recipe, rows, maxRows, maxBytes) =>
      (recipe.selectBatch rows maxRows maxBytes).isOk).length = 2 ∧
    cases.length = 13 := by
  native_decide

theorem exactWireDecisions :
    (wireCases.map fun (_, selected, response) => response.admitted selected) =
      [true, true] ++ List.replicate 10 false := by
  native_decide

end VerticalPooSpec.Pseudonymization.TableBatchTests
