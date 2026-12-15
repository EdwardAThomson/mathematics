import Lean
import LemmaMProjections
open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let mut n := 0
  let mut bad : Array Name := #[]
  for (nm, _) in env.constants.toList do
    if (`LemmaMProjections).isPrefixOf nm && !nm.isInternal then
      n := n + 1
      let ax ← Lean.collectAxioms nm
      for a in ax do
        if a != ``propext && a != ``Classical.choice && a != ``Quot.sound then
          bad := bad.push nm
  IO.println s!"constants audited: {n}; with non-standard axioms: {bad.size} {bad}"
