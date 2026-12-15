import Lean
import RayoBoolos.ZermeloLevels

#print axioms RayoBoolos.ZermeloLevels.sat_vOmegaF
#print axioms RayoBoolos.ZermeloLevels.sat_powF
#print axioms RayoBoolos.ZermeloLevels.sat_levF
#print axioms RayoBoolos.ZermeloLevels.size_levF
#print axioms RayoBoolos.ZermeloLevels.sat_rel
#print axioms RayoBoolos.ZermeloLevels.size_rel_le
#print axioms RayoBoolos.ZermeloLevels.names_nameUp
#print axioms RayoBoolos.ZermeloLevels.size_nameUp_le
#print axioms RayoBoolos.ZermeloLevels.zermelo_levels
#print axioms RayoBoolos.ZermeloLevels.zermelo_levels_univ
#print axioms RayoBoolos.ZermeloLevels.names_zero

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let mut n := 0
  let mut bad : Array Name := #[]
  for (nm, _) in env.constants.toList do
    if (`RayoBoolos.ZermeloLevels).isPrefixOf nm && !nm.isInternal then
      n := n + 1
      let ax ← Lean.collectAxioms nm
      for a in ax do
        if a != ``propext && a != ``Classical.choice && a != ``Quot.sound then
          bad := bad.push nm
  IO.println s!"constants audited: {n}; with non-standard axioms: {bad.size} {bad}"
