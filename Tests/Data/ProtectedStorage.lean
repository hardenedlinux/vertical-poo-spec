import Productions.Data.ProtectedStorageFixture
import Productions.Data.ProtectedStorageQuantitative

/-!
Kernel Verification & Axiom Audit for Protected Storage (`Data.ProtectedStorage`).
Zero `native_decide` (`0 Lean.ofReduceBool`, `0 sorryAx`).
-/

namespace VerticalPooSpec.Data.ProtectedStorageTests

open VerticalPooSpec.Data.ProtectedStorageFixture

#guard (intentCases.map fun (_, intent, claim, current) => intent.admitted claim current) ==
  [true, true, false, false, false, false, false, false, false, false,
   false, false, false, false]

#guard (publicationCases.map fun (_, publication, claim, current) =>
    publication.preRootAdmitted claim current) ==
  [true, false, false, false, false, false, false, false, false]

#guard (commitCases.map fun (_, publication, claim, current, physical, existing) =>
    publication.commitDisposition claim current physical existing) ==
  [.apply, .reject, .reject, .reject, .reject, .reject, .reject,
   .reject, .reject, .replay, .reject, .reject, .reject, .reject]

#guard (readCases.map fun (_, read, claim, current, committed) =>
    read.admitted claim current committed) ==
  [true, true] ++ List.replicate 16 false

#guard (readReleaseCases.map fun (_, read, claim, before, committedBefore,
    after, committedAfter) =>
    read.releaseAdmitted claim before after committedBefore committedAfter) ==
  [true, true] ++ List.replicate 9 false

/-! ## Quantitative Anti-Hardcoding, Stateful Fail-Closed & C4 Schedule Checks -/

#guard (LeanPoo.Challenge.evalBehavioralContract storageBehavioralBundle).isPassed == true
#guard storageQuantitativePipelineOk == true

/-! ## Kernel Axiom Audit (`0 sorryAx`, `0 Lean.ofReduceBool`) -/

#print axioms storageChildLimitScaleLaw
#print axioms storageReadReleaseFailClosedLaw
#print axioms storageStatefulFailClosedLaw
#print axioms storage_rejects_ok_on_fault
#print axioms storage_rejects_partial_mutation

end VerticalPooSpec.Data.ProtectedStorageTests
