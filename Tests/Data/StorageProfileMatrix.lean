import Productions.Data.StorageProfileMatrix

namespace VerticalPooSpec.Data.StorageProfileMatrixTests

open VerticalPooSpec.Data.StorageProfileMatrix

theorem completeCrossProduct : cases.length = 16 := by native_decide

theorem everyCaseComposesThroughLeanPoo :
    (cases.all fun (_, effect, current) =>
      (protectedDecision? effect current).isSome) = true := by
  native_decide

theorem rawAllowsFour :
    (cases.filter fun (_, effect, current) => rawAllowed effect current).length = 4 := by
  native_decide

theorem protectedAllowsSix :
    (cases.filter fun (_, effect, current) => protectedAllowed effect current).length = 6 := by
  native_decide

end VerticalPooSpec.Data.StorageProfileMatrixTests
