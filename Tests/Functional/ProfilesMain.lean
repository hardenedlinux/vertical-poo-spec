import Tests.Functional.Profiles

def main (args : List String) : IO Unit := do
  VerticalPooSpec.FunctionalProfilesTest.runNative
  match args with
  | ["--checks-only"] => pure ()
  | [] => VerticalPooSpec.FunctionalProfilesTest.runWorkloads none
  | ["--probe", name] => VerticalPooSpec.FunctionalProfilesTest.runWorkloads (some name)
  | _ => throw (IO.userError "usage: objectProfilesNative [--probe NAME|--checks-only]")
