import Lean

set_option autoImplicit false

open Lean

private def allowedAxioms : List Name :=
  [`propext, `Quot.sound, `Classical.choice]

private def toModuleName (root : System.FilePath) (path : System.FilePath) : Option Name := do
  let rel ← path.toString.dropPrefix? (root.toString ++ "/")
  let stem ← rel.toString.dropSuffix? ".lean"
  let parts := stem.toString.splitOn "/"
  return parts.foldl (fun acc part => acc.str part) `RightNestedParsing

private def discoverLibraryModules : IO (Array Name) := do
  let root : System.FilePath := "RightNestedParsing"
  let entries ← root.walkDir
  let mut mods : Array Name := #[`RightNestedParsing]
  for entry in entries do
    if entry.extension == some "lean" then
      match toModuleName root entry with
      | some modName => mods := mods.push modName
      | none => throw (IO.userError s!"failed to map path to module name: {entry}")
  return mods.qsort Name.lt

private def collectAxiomsRec (env : Environment) (start : Name) : NameSet :=
  Id.run do
    let mut visited : NameSet := {}
    let mut axioms : NameSet := {}
    let mut stack : List Name := [start]
    while !stack.isEmpty do
      match stack with
      | [] => break
      | current :: rest =>
          stack := rest
          if visited.contains current then
            continue
          visited := visited.insert current
          match env.find? current with
          | none => pure ()
          | some info =>
              match info with
              | .axiomInfo _ => axioms := axioms.insert current
              | _ =>
                  for dep in info.getUsedConstantsAsSet do
                    if !visited.contains dep then
                      stack := dep :: stack
    return axioms

private def axiomRank : Name → Nat
  | `propext => 0
  | `Classical.choice => 1
  | `Quot.sound => 2
  | _ => 3

private def isUserPublicTheorem (env : Environment) (name : Name) : Bool :=
  match env.find? name with
  | some (.thmInfo _) =>
      if isPrivateName name then false
      else if name.isInternal then false
      else if isAuxRecursor env name then false
      else if isNoConfusion env name then false
      else if env.isProjectionFn name then false
      else
        match name with
        | .str parent suffix =>
            let parentStr :=
              match parent with
              | .str _ p => p
              | _ => ""
            !(parentStr == "mk" || parentStr == "brecOn" || parentStr == "below" ||
              parentStr == "rec" || parentStr == "casesOn" ||
              suffix.startsWith "eq_" || suffix.startsWith "match_" || suffix.startsWith "_eq_" ||
              suffix.startsWith "ofNat_" || suffix.startsWith "toCtorIdx" ||
              suffix.endsWith ".eq_def" || suffix.endsWith "_eq_1" || suffix.endsWith "_eq_2" ||
              suffix.endsWith "_ctorIdx" || suffix.endsWith "ctorIdx" ||
              suffix == "congr_simp" || suffix == "elim" || suffix == "rec" || suffix == "eq" ||
              suffix == "brecOn" || suffix == "below" || suffix == "recOn" || suffix == "casesOn" ||
              suffix == "noConfusion" || suffix == "noConfusionType" || suffix == "sizeOf_spec" ||
              suffix == "injEq" || suffix == "inj")
        | _ => false
  | _ => false

private def parseGuardedAxiomTheorems (path : System.FilePath) : IO (List Name) := do
  let content ← IO.FS.readFile path
  let prefixStr := "#guard_msgs in #print axioms "
  let mut result : List Name := []
  for rawLine in content.splitOn "\n" do
    let line := rawLine.trimAscii.toString
    match line.dropPrefix? prefixStr with
    | some tail =>
        let rawName := tail.toString.trimAscii.toString
        let parts := rawName.splitOn "."
        let parsed := parts.foldl (fun acc part => acc.str part) Name.anonymous
        result := parsed :: result
    | none => pure ()
  return result.reverse

def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let diskModules ← discoverLibraryModules
  let env ← importModules #[{ module := `RightNestedParsing }] {} (loadExts := false)
  let mut errors : Array String := #[]

  let mut moduleIdxSet : Array Nat := #[]
  for modName in diskModules do
    match env.getModuleIdxFor? modName with
    | none =>
        match env.header.moduleNames.idxOf? modName with
        | none => errors := errors.push s!"unimported module on disk: {modName}"
        | some idx => moduleIdxSet := moduleIdxSet.push idx
    | some idx => moduleIdxSet := moduleIdxSet.push idx

  for idx in moduleIdxSet do
    let modName := env.header.moduleNames[idx]!
    let modData := env.header.moduleData[idx]!
    for imp in modData.imports do
      if imp.module == `Lean || imp.module.getRoot == `Lean then
        errors := errors.push s!"library module {modName} imports Lean internals: {imp.module}"

  let mut checkedCount : Nat := 0
  let mut publicTheorems : Array (Name × List Name) := #[]

  for (name, info) in env.constants.map₁ do
    match env.getModuleIdxFor? name with
    | none => pure ()
    | some idx =>
        if moduleIdxSet.contains idx then
          checkedCount := checkedCount + 1
          match info with
          | .opaqueInfo _ =>
              errors := errors.push s!"opaque declaration forbidden: {name}"
          | .axiomInfo _ =>
              errors := errors.push s!"custom axiom declaration forbidden: {name}"
          | .thmInfo _ | .defnInfo _ =>
              let used := collectAxiomsRec env name
              let usedList := used.toList.mergeSort (fun a b =>
                if axiomRank a != axiomRank b then axiomRank a < axiomRank b
                else a.toString < b.toString)
              let disallowed := usedList.filter (fun ax => !allowedAxioms.contains ax)
              if !disallowed.isEmpty then
                errors := errors.push s!"{name} depends on disallowed axioms: {disallowed}"
              if isUserPublicTheorem env name then
                publicTheorems := publicTheorems.push (name, usedList)
          | _ => pure ()

  publicTheorems := publicTheorems.qsort (fun a b => a.1.toString < b.1.toString)

  if checkedCount == 0 then
    errors := errors.push "no library declarations were audited"

  let axiomsFile : System.FilePath := "RightNestedParsingAxioms.lean"
  if !(← axiomsFile.pathExists) then
    errors := errors.push s!"missing axioms list file: {axiomsFile}"
  else
    let guarded ← parseGuardedAxiomTheorems axiomsFile
    let pubNames := publicTheorems.map Prod.fst
    for name in pubNames do
      if !guarded.contains name then
        errors := errors.push s!"public theorem missing from RightNestedParsingAxioms.lean: {name}"
    for name in guarded do
      if !pubNames.contains name then
        errors := errors.push s!"entry in RightNestedParsingAxioms.lean is not a public library theorem: {name}"

  if !errors.isEmpty then
    for err in errors do
      IO.eprintln s!"AUDIT ERROR: {err}"
    return 1

  IO.println s!"Audit passed: {diskModules.size} modules, {checkedCount} declarations, {publicTheorems.size} public theorems (0 opaque, 0 custom axioms, 0 sorryAx, 100% axiom-list coverage)."
  return 0
