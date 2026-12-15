import Lean
import RayoBoolos.AbstractNaming
import RayoBoolos.AbstractNamingLinear
import RayoBoolos.AnyTheory
import RayoBoolos.Basic
import RayoBoolos.Binary
import RayoBoolos.BoolosBig
import RayoBoolos.BusyBeaver
import RayoBoolos.CompactCode
import RayoBoolos.Decided
import RayoBoolos.Domination
import RayoBoolos.HardWire
import RayoBoolos.Minimization
import RayoBoolos.NoExactValue
import RayoBoolos.OmegaHalting
import RayoBoolos.Probe
import RayoBoolos.PureSetNumerals
import RayoBoolos.Sanity
import RayoBoolos.TNames
import RayoBoolos.TruthCompact
import RayoBoolos.TruthNaming
import RayoBoolos.UpperBound
import RayoBoolos.ZermeloArith
import RayoBoolos.ZermeloNaming
import RayoBoolos.ZermeloNumerals
import RayoBoolos.ZermeloRelNumerals
open Lean Elab Command in
elab "#audit_axioms" : command => do
  let env ← getEnv
  let pfx : Name := `RayoBoolos
  let mut n := 0
  let mut tally : Std.HashMap String Nat := {}
  let mut bad : Array String := #[]
  for (c, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? c | continue
    let mod := (env.header.moduleNames.getD idx.toNat .anonymous)
    unless pfx.isPrefixOf mod do continue
    if c.isInternal then continue
    n := n + 1
    let axs ← liftCoreM <| Lean.collectAxioms c
    let key := toString (axs.qsort (·.toString < ·.toString)).toList
    tally := tally.insert key (tally.getD key 0 + 1)
    for a in axs do
      unless a == `propext || a == `Classical.choice || a == `Quot.sound do
        bad := bad.push s!"{c} uses {a}"
    if ci matches .axiomInfo _ then bad := bad.push s!"{c} is an axiom declaration"
  logInfo m!"audited {n} public constants in modules under {pfx}"
  for (k, v) in tally.toList do logInfo m!"{v} constants depend on {k}"
  logInfo m!"non-standard: {bad.size}"
  for b in bad do logInfo m!"{b}"
#audit_axioms
