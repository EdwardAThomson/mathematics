import Lean
import FiniteAlephAmalgam
open Lean Elab Command in
elab "#audit_axioms" : command => do
  let env ← getEnv
  let pfx : Name := `FiniteAlephAmalgam
  let mut n := 0
  let mut tally : Std.HashMap String Nat := {}
  let mut bad : Array String := #[]
  let mut lines : Array String := #[]
  for (c, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? c | continue
    let mod := (env.header.moduleNames.getD idx.toNat .anonymous)
    unless pfx.isPrefixOf mod do continue
    if c.isInternal then continue
    n := n + 1
    let axs ← liftCoreM <| Lean.collectAxioms c
    let axsS := (axs.qsort (·.toString < ·.toString)).toList
    let key := toString axsS
    tally := tally.insert key (tally.getD key 0 + 1)
    if ci matches .thmInfo _ then lines := lines.push s!"theorem {c}: {axsS}"
    for a in axs do
      unless a == `propext || a == `Classical.choice || a == `Quot.sound do
        bad := bad.push s!"{c} uses {a}"
    if ci matches .axiomInfo _ then bad := bad.push s!"{c} is an axiom declaration"
  logInfo m!"audited {n} public constants in module {pfx}"
  for (k, v) in tally.toList do logInfo m!"{v} constants depend on {k}"
  for l in lines.qsort (· < ·) do logInfo m!"{l}"
  logInfo m!"non-standard: {bad.size}"
  for b in bad do logInfo m!"{b}"
#audit_axioms
