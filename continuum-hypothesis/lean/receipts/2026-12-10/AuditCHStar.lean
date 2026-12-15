import Lean
import RayoBoolos.CHStar
open Lean Elab Command in
elab "#audit_chstar" : command => do
  let env ← getEnv
  let mods : List Name := [`RayoBoolos.CHStar]
  for m in mods do
    let mut thms : Array String := #[]
    let mut n := 0
    let mut bad := 0
    for (c, ci) in env.constants.toList do
      let some idx := env.getModuleIdxFor? c | continue
      unless env.header.moduleNames.getD idx.toNat .anonymous == m do continue
      if c.isInternal then continue
      n := n + 1
      let axs ← liftCoreM <| Lean.collectAxioms c
      for a in axs do
        unless a == `propext || a == `Classical.choice || a == `Quot.sound do bad := bad + 1
      if ci matches .axiomInfo _ then bad := bad + 1
      if ci matches .thmInfo _ then
        thms := thms.push s!"  {c}: {(axs.qsort (·.toString < ·.toString)).toList}"
    logInfo m!"{m}: {n} public constants, {thms.size} theorems, non-standard: {bad}"
    for l in thms.qsort (· < ·) do logInfo m!"{l}"
#audit_chstar
