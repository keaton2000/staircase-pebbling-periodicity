import Lean
import Lean.Replay
open Lean
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let full ← importModules #[{module := `Universal}] {}
  let mut imports : Array Import := #[]
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut modules := 0
  for i in [:full.header.moduleNames.size] do
    let m := full.header.moduleNames[i]!
    if m.getRoot == `Universal then
      let data := full.header.moduleData[i]!
      IO.println s!"{m}: {data.constants.size} entries"
      modules := modules + 1
      for imp in data.imports do
        if imp.module.getRoot != `Universal then imports := imports.push imp
      for c in data.constants do
        if let .axiomInfo _ := c then
          unless c.isUnsafe do throw (IO.userError s!"unexpected axiom {c.name}")
        decls := decls.insert c.name c
  unless modules == 7 do throw (IO.userError "missing modules")
  let base ← importModules imports {}
  let checked ← Lean.Environment.replay decls base
  let mut count := 0
  for (k,c) in decls do
    unless c.isUnsafe || c.isPartial do
      unless checked.contains k do throw (IO.userError s!"missing {k}")
      count := count+1
  for k in [`universal_staircase_pebbling, `Strip.staircase_concentration] do
    if base.contains k || !checked.contains k then throw (IO.userError s!"invalid {k}")
  IO.println s!"Kernel replay passed for {count} safe total entries of {decls.size}."
