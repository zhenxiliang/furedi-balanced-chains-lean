import Export
open Lean

-- The root imports all mathematical modules listed by the proof package.
-- Restrict the starting set, then follow all dependencies, including the libraries.
def main (args : List String) : IO Unit := do
  let [root, code] := args | throw (IO.userError "usage: dumpmath module CODE.sha256")
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := root.toName}] {} (trustLevel := 0) (loadExts := false)
  let mut names : NameSet := {}
  for line in (← IO.FS.readFile code).splitOn "\n" do
    if line.endsWith ".lean" then
      let modName := (line.splitOn "lean/").getLast!.dropRight 5
      if modName != "ProofAudit" then names := names.insert modName.toName
  let mut dumped : Array Name := #[]
  let mut modules := 0
  for (m,info) in env.header.moduleNames.zip env.header.moduleData do
    if names.contains m then
      modules := modules + 1
      names := names.erase m
      for ci in info.constants do
        if !ci.isUnsafe && !ci.isPartial then
          if ci.isAxiom then throw (IO.userError s!"axiom {ci.name}")
          dumped := dumped.push ci.name
  if !names.isEmpty then throw (IO.userError s!"missing modules {names.toList}")
  IO.eprintln s!"Exporting {dumped.size} safe entries in {modules} modules"
  M.run env do
    initState env
    dumpMetadata
    for c in dumped do dumpConstant c
    let st ← get
    IO.eprintln s!"Exported {st.visitedConstants.size} names, {st.visitedExprs.size} expressions."
