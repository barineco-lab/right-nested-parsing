import NecoLean
import ProfileSpec

set_option autoImplicit false

open RightNestedParsingCli.ProfileSpec

inductive CliCommand where
  | check (profilePath : String)
  | parse (profilePath : String) (sourceText : String) (fromFile : Bool)
  | trace (profilePath : String) (sourceText : String) (fromFile : Bool)
  | compare (profileAPath : String) (profileBPath : String) (inputA : String) (inputB : String)
  | mutateCheck (profilePath : String)
  deriving Repr, BEq

private def findOptValue? (opts : List NecoLean.Cli.DecodedOption) (name : String) : Option String :=
  (opts.find? (fun o => o.name == name)).bind NecoLean.Cli.DecodedOption.value

private def cliSchema : NecoLean.Cli.Schema CliCommand where
  commands := [
    { name := "check", positional := 1 },
    { name := "parse", options := [{ name := "--file", kind := .flag }], positional := 2 },
    { name := "trace", options := [{ name := "--file", kind := .flag }], positional := 2 },
    { name := "compare", options := [{ name := "--input-b", kind := .required }], positional := 3 },
    { name := "mutate-check", positional := 1 }
  ]
  decodeCommand := fun decoded =>
    match decoded.command, decoded.positionals with
    | "check", [profilePath] => .ok (.check profilePath)
    | "parse", [profilePath, target] =>
        .ok (.parse profilePath target (decoded.flags.contains "--file"))
    | "trace", [profilePath, target] =>
        .ok (.trace profilePath target (decoded.flags.contains "--file"))
    | "compare", [profA, profB, inputA] =>
        let inputB := (findOptValue? decoded.options "--input-b").getD inputA
        .ok (.compare profA profB inputA inputB)
    | "mutate-check", [profilePath] =>
        .ok (.mutateCheck profilePath)
    | _, _ => .error (.invalidCommand "invalid positional arguments")

private def printJson (val : NecoLean.Json.Value) : IO UInt32 :=
  match NecoLean.Json.encodeText val with
  | .ok text => do
      IO.println text
      return 0
  | .error err => do
      IO.eprintln s!"json encode error: {reprStr err}"
      return 1

private def emitCliOutcome (outcome : CliOutcome) : IO UInt32 := do
  if let some text := outcome.stdout then
    IO.println text
  if let some text := outcome.stderr then
    IO.eprintln text
  return outcome.exitCode

private def readProfileFile (path : String) : IO (Except String ValidatedProfile) := do
  match ← NecoLean.System.readBytes path with
  | .error err => pure (.error s!"read error: {formatSystemFailure err}")
  | .ok bytes =>
      match loadProfileBytes bytes with
      | .error err => pure (.error s!"profile validation failed: {reprStr err}")
      | .ok prof => pure (.ok prof)

private def resolveInputBytes (target : String) (fromFile : Bool) : IO (Except String (List UInt8)) := do
  if fromFile then
    match ← NecoLean.System.readBytes target with
    | .ok b => pure (.ok b.toList)
    | .error err => pure (.error s!"input read error: {formatSystemFailure err}")
  else
    pure (.ok (bytesOfString target))

def main (args : List String) : IO UInt32 := do
  match NecoLean.Cli.decode cliSchema args with
  | .error _ =>
      IO.eprintln "usage:"
      IO.eprintln "  right-nested-parsing-cli check <profile.kdl>"
      IO.eprintln "  right-nested-parsing-cli parse [--file] <profile.kdl> <input-or-path>"
      IO.eprintln "  right-nested-parsing-cli trace [--file] <profile.kdl> <input-or-path>"
      IO.eprintln "  right-nested-parsing-cli compare <profile-a.kdl> <profile-b.kdl> <input-a> [--input-b <input-b>]"
      IO.eprintln "  right-nested-parsing-cli mutate-check <profile.kdl>"
      return 2
  | .ok (.check profilePath) =>
      match ← readProfileFile profilePath with
      | .error msg => IO.eprintln msg; return 1
      | .ok profile => printJson (profileSummaryJson profile)
  | .ok (.parse profilePath target fromFile) =>
      match ← readProfileFile profilePath with
      | .error msg => IO.eprintln msg; return 1
      | .ok profile =>
          match ← resolveInputBytes target fromFile with
          | .error msg => IO.eprintln msg; return 1
          | .ok sourceBytes =>
              match parseWithProfile profile sourceBytes with
              | .error err => IO.eprintln s!"parse rejected: {reprStr err}"; return 1
              | .ok report => printJson (reportToJson report)
  | .ok (.trace profilePath target fromFile) =>
      match ← readProfileFile profilePath with
      | .error msg => IO.eprintln msg; return 1
      | .ok profile =>
          match ← resolveInputBytes target fromFile with
          | .error msg => IO.eprintln msg; return 1
          | .ok sourceBytes =>
              match traceWithProfile profile sourceBytes with
              | .error err => IO.eprintln s!"trace rejected: {reprStr err}"; return 1
              | .ok traceText =>
                  IO.println traceText
                  return 0
  | .ok (.compare profAPath profBPath inputA inputB) =>
      match ← readProfileFile profAPath, ← readProfileFile profBPath with
      | .error msg, _ => IO.eprintln msg; return 1
      | _, .error msg => IO.eprintln msg; return 1
      | .ok profA, .ok profB =>
          match compareProfilesJson profA profB (bytesOfString inputA) (bytesOfString inputB) with
          | .error err => IO.eprintln s!"compare rejected: {reprStr err}"; return 1
          | .ok val => printJson val
  | .ok (.mutateCheck profilePath) =>
      match ← readProfileFile profilePath with
      | .error msg => IO.eprintln msg; return 1
      | .ok profile =>
          let report := runMutationCheck profile
          emitCliOutcome (formatMutationCheckOutcome report)
