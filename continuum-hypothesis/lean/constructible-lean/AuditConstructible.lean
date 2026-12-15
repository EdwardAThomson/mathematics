import Lean
import Constructible

/-! Axiom audit: each line should list only `propext`, `Classical.choice`, `Quot.sound`. -/

#print axioms Constructible.card_Def_le
#print axioms Constructible.L_add_one
#print axioms Constructible.L_of_isSuccPrelimit
#print axioms Constructible.ordinal_mem_L_iff
#print axioms Constructible.card_L_of_omega0_le
#print axioms Constructible.card_L_omega1
#print axioms Constructible.continuum_eq_aleph1_of_powerset_subset
#print axioms Constructible.collapse_injOn
#print axioms Constructible.sat_iff_of_iso
#print axioms Constructible.sat_sep_iff
#print axioms Constructible.collapse_L
#print axioms Constructible.isHull_hull
#print axioms Constructible.constructibleRealsCountableLevel
#print axioms Constructible.continuum_eq_aleph1_of_VEqL
#print axioms Constructible.mk_real_eq_aleph1_of_VEqL
#print axioms Constructible.wellFounded_ltAt
#print axioms Constructible.trichotomous_ltAt
#print axioms Constructible.ltAt_iff_LtL
#print axioms Constructible.wellFounded_LtL
#print axioms Constructible.LtL_trichotomous
#print axioms Constructible.LtL_trans
#print axioms Constructible.realLt_total
#print axioms Constructible.countable_realLt
#print axioms Constructible.realLt_wellOrder_of_VEqL

/-! Whole-library audit: every public constant of every `Constructible.*` module. -/

open Lean Elab Command in
elab "#audit_constructible" : command => do
  let env ← getEnv
  let mods : List Name := [`Constructible.Def, `Constructible.Hierarchy, `Constructible.Card,
    `Constructible.Godel, `Constructible.Collapse, `Constructible.Condensation, `Constructible.Hull,
    `Constructible.Order, `Constructible.Reals]
  let mut total := 0
  let mut totalThms := 0
  let mut bad := 0
  for m in mods do
    let mut n := 0
    let mut t := 0
    for (c, ci) in env.constants.toList do
      let some idx := env.getModuleIdxFor? c | continue
      unless env.header.moduleNames.getD idx.toNat .anonymous == m do continue
      if c.isInternal then continue
      n := n + 1
      let axs ← liftCoreM <| Lean.collectAxioms c
      for a in axs do
        unless a == `propext || a == `Classical.choice || a == `Quot.sound do bad := bad + 1
      if ci matches .axiomInfo _ then bad := bad + 1
      if ci matches .thmInfo _ then t := t + 1
    logInfo m!"{m}: {n} public constants, {t} theorems"
    total := total + n
    totalThms := totalThms + t
  logInfo m!"total: {total} public constants, {totalThms} theorems, non-standard axioms: {bad}"

#audit_constructible
