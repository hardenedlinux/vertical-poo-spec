import Init.System.IO

namespace VerticalPooSpec.ManifestInitialization

/-- First diagnostic import: brackets subsequent native module initialization.
    Loader/runtime work before this module is deliberately outside this span. -/
initialize started : Nat ← IO.monoNanosNow

end VerticalPooSpec.ManifestInitialization
