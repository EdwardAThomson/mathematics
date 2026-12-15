# Freiling's darts, the ZFC part (Lean)

Lean-coverage target 6 of [LEAN-COVERAGE.md](../LEAN-COVERAGE.md) (§5).
Written and built 2026-12-10 by Claude (an AI model). Paper source:
[FREILING-DARTS-AS-NAMING.md](../../proofs/FREILING-DARTS-AS-NAMING.md) §1 (AX ↔ ¬CH) and §2
(Proposition 1).

## What is proved

Seven modules, 1,564 lines, 94 theorems and 5 instances, Lean 4.32.2 + Mathlib (commit
`905b958`, the same Mathlib as `konig-lean` and `rayo-lean-boolos`) + Foundation (commit
`31bb585`, as in `rayo-lean-boolos`; it pins that Mathlib). No forcing, no `L`. The fourth
module, `SigmaOneOne.lean` (2026-12-11), closes the one paper step of the first three:
Σ¹₁ names define analytic sets. The fifth, `GoodWellOrder.lean` (2026-12-11), proves
Proposition 2 from a good Σ¹₂ well-order of the reals taken as a hypothesis. The sixth,
`Sigma12Measurable.lean` (2026-12-12), proves the opposite side, MDA₂ from Σ¹₂ measurability.
The seventh, `FromVEqL.lean` (2026-12-14), takes the well-order from `V = L`: it requires the
sibling project [`../constructible-lean`](../constructible-lean/README.md) as a path dependency
(same Mathlib pin) and leaves only Addison's definability as a named hypothesis.

**[FreilingDarts/Sierpinski.lean](FreilingDarts/Sierpinski.lean)**: cardinal arithmetic only.

| Theorem | Statement |
|---|---|
| `freilingAX_iff` | for any type α: Freiling's AX on α ↔ ℵ₁ < #α |
| **`freilingAX_real_iff_not_CH`** | **AX ↔ ¬CH** (for ℝ; CH is `𝔠 = ℵ₁`) |
| `sierpinski_iff` | #α ≤ ℵ₁ ↔ α × α = (set with countable vertical sections) ∪ (set with countable horizontal sections) |
| **`CH_iff_exists_sierpinskiSet`** | **Sierpiński 1919: CH ↔ the plane splits that way** |
| `not_freilingAX_iff_exists_sierpinskiSet` | ¬AX on α ↔ a Sierpiński set exists |

The CH ⇒ ¬AX direction uses the ω₁-type well-order with countable initial segments
(Mathlib's `ℵ₁.ord.ToType`); ¬CH ⇒ AX is the "ℵ₁ points, union of their countable sets
has size ℵ₁" argument of the note.

**[FreilingDarts/Lusin.lean](FreilingDarts/Lusin.lean)**: Lusin's theorem, which Mathlib
does not have.

| Theorem | Statement |
|---|---|
| **`AnalyticSet.nullMeasurableSet'`** | an analytic set in a Hausdorff space is null-measurable for every finite Borel measure |
| `exists_isCompact_subset_range_le` | inner regularity: c < μ(f(ℕ^ℕ)) ⇒ a compact K ⊆ f(ℕ^ℕ) with c ≤ μ K |

**[FreilingDarts/MDA.lean](FreilingDarts/MDA.lean)**: Proposition 1 and the measure side
of Sierpiński.

| Theorem | Statement |
|---|---|
| `prod_null_of_countable_sections`, `…_hsections` | Fubini step: a null-measurable plane set with countable vertical (horizontal) sections is null, for an atomless second (first) factor |
| `not_nullMeasurableSet_of_sierpinskiSet` | a Sierpiński set is not μ ⊗ μ-measurable, for every nonzero atomless s-finite μ |
| `iterated_integrals_of_sierpinskiSet` | for an atomless probability μ, ∫∫ over vertical sections first = 0 and over horizontal sections first = 1 (the note's "0 and 1") |
| `exists_not_nullMeasurableSet_of_CH` | CH ⇒ a Sierpiński subset of ℝ² that is not Lebesgue measurable: where the darts argument uses Fubini illegitimately |
| **`mda1`** | **Proposition 1 (MDA₁)**: for every countable family of analytic names and all finite atomless μ, ν on Cantor space, μ ⊗ ν-almost every pair (x, y) has neither dart named from the other |
| `da1`, `da1_coin` | DA₁: such a pair exists; `coin` (fair coins, `Measure.infinitePi`) is atomless |

**[FreilingDarts/SigmaOneOne.lean](FreilingDarts/SigmaOneOne.lean)**: the Σ¹₁ bridge.
Syntax and semantics are Foundation's second-order logic (`LO.SecondOrder.Semiformula`,
Tarski semantics `EvalAux` with set quantifiers over all of `Set ℕ`). Foundation's formulas
are in negation normal form, so *arithmetical* = no set quantifier (`IsArith`) and
*Σ¹₁* = no universal set quantifier (`IsSigma11`; this contains the normal form ∃X ψ with ψ
arithmetical, `isSigma11_exs₂`). The number structure is any `Structure L ℕ` (for the
corollaries, the standard model of `ℒₒᵣ`); reals are points of `ℕ → Bool`.

| Theorem | Statement |
|---|---|
| `measurableSet_defSet_of_isArith` | an arithmetical formula with `N` set variables defines a Borel subset of `(ℕ → Bool)^N`, for any values of its number variables and any parameters |
| **`analyticSet_defSet_of_isSigma11`** | **a Σ¹₁ formula defines an analytic set** (atoms clopen; ∧ ∨ ∃n ∀n countable ∩/∪; ∃X a projection, `defSet_exs₂`) |
| `analyticSet_name` | a name φ(n, X) defines an analytic subset of Cantor space for each n |
| `countable_semiformula` | countable language and free variables ⇒ countably many formulas (Gödel numbering `godel`, injective) |
| **`mda1_sigma11`**, `da1_sigma11` | Proposition 1 / DA₁ for any countable family of Σ¹₁ names, any language, any real and number parameters |
| **`mda1_sigma11_lightface`** | **Proposition 1 for all lightface Σ¹₁ names of second-order arithmetic at once** |
| **`mda1_sigma11_boldface`**, `da1_sigma11_boldface` | the same for all Σ¹₁ names in a fixed real parameter `a` |
| `lightfaceSet_mem`, `named_self` | sanity: the name `n ∈ X` names `x` from `x`, so `Named` is not vacuous |

### What "level-1 name" means in Lean

Darts are points of Cantor space `ℕ → Bool` (subsets of ω). In `MDA.lean` a naming family
is any countable family `φ e n` of analytic sets, and `y` is named from `x` by `e` when
`y = {n | x ∈ φ e n}`. In `SigmaOneOne.lean` the family is the actual one: `φ e n` is
`{x | φ_e(n, x)}` for `φ_e` ranging over all Σ¹₁ formulas of second-order arithmetic
(`LightfaceName`), or all Σ¹₁ formulas with one free set variable read as a fixed real `a`
(`BoldfaceName`), evaluated in the standard model with full second-order semantics. The
classical step "Σ¹₁-definable ⇒ analytic" is now proved, so no paper step remains in
Proposition 1. Not formalised: the Π¹₁/Σ¹₂ levels (not needed), and the equivalence of
`IsSigma11` with the ∃X ψ normal form (also not needed: the theorems cover the larger class).

**[FreilingDarts/GoodWellOrder.lean](FreilingDarts/GoodWellOrder.lean)**: Proposition 2
(§3 of the note, stated there under `V = L`). Lean has no `L`, so the one consequence of
`V = L` the paper proof uses (Addison; Moschovakis 5A) is a **hypothesis**:
`GoodSigma12WellOrder F` = a strict well-order `<` of Cantor space with a Σ¹₂ graph, plus one
Σ¹₂ formula `ψ(n, k, X)` such that every `y < x` is a column `{n | ψ(n, k, x)}`. Only totality
and goodness are used (`GoodSigma12Order`); classical "good" asks for Δ¹₂, and only the Σ¹₂
half is needed. A *level-2 name* is a Σ¹₂ formula `φ(n, c⃗, X)` of Foundation's second-order
arithmetic plus number constants `c⃗` (the note's "number constants allowed"); `F2 F x y` is
`y ∈ f₂(x)`. Σ¹₂ is taken in negation normal form (`IsSigma12`: ∀X only in front of a Π¹₁
formula); it contains the normal form ∃X Π¹₁ and Σ¹₁. `F` reads the real parameters, so every
theorem is lightface (`F = Empty.elim`, `V = L`) and boldface (`F` reads `a`, `V = L[a]`).

| Theorem | Statement |
|---|---|
| `countable_F2`, `F2_self` | f₂(x) is countable; x ∈ f₂(x) |
| `GoodSigma12Order.F2_of_lt` | goodness gives names: y < x ⇒ y ∈ f₂(x), by "the k-th predecessor of x" |
| `GoodSigma12Order.countable_lt` | so initial segments are countable |
| **`GoodSigma12Order.prop2`** | **Proposition 2: x ∈ f₂(y) or y ∈ f₂(x), for all x, y** |
| `GoodSigma12Order.not_DA2`, `not_freilingAX` | DA₂ fails; f₂ is a counterexample to AX |
| `GoodSigma12Order.countable_not_F2`, `sierpinskiSet_F2` | every y is in f₂(x) for all but countably many x; the naming relation is a Sierpiński set |
| **`GoodSigma12Order.prop2_integrals`** | **∫_x μ{y : y ∈ f₂(x)} = 0, μ{x : y ∈ f₂(x)} = 1 for every y**, any atomless probability μ |
| `GoodSigma12Order.continuumHypothesis` | the hypothesis implies CH |
| **`prop2_lightface`**, **`prop2_boldface`** | the bundled statements for a good Σ¹₂ (resp. Σ¹₂(a)) well-order; the boldface one is the converse half of Theorem 8 |

Not in Lean: that `IsSigma12` formulas are equivalent to the ∃X Π¹₁ normal form (true by
countable choice; not needed). The well-order itself now comes from `V = L` in `FromVEqL.lean`
(below), up to Addison's definability.

**[FreilingDarts/Sigma12Measurable.lean](FreilingDarts/Sigma12Measurable.lean)**: the other
side of level 2 (§4 Corollary of the note). Hypothesis `Sigma12Measurable μ F`: every set of
reals defined by a Σ¹₂(F) formula (any number values) is μ-null-measurable. This holds under
large cardinals; that is not formalised.

| Theorem | Statement |
|---|---|
| `mda_of_nullMeasurable` | Proposition 1's argument for any countable family of null-measurable name sets |
| **`mda2`**, `mda2_coin` | **MDA₂**: under Σ¹₂ measurability for μ and ν (finite, atomless), μ ⊗ ν-almost every pair is mutually level-2 unnameable |
| `da2` | DA₂: such a pair exists |
| **`not_sigma12Measurable_of_good`** | **a good Σ¹₂ order refutes Σ¹₂ measurability** for fair coins (DA₂ would both hold and fail) |
| `level2_dichotomy_lightface`, `level2_dichotomy_boldface` | both sides bundled: measurability ⇒ the darts win; good well-order (V = L, V = L[a]) ⇒ measurability fails |

**[FreilingDarts/FromVEqL.lean](FreilingDarts/FromVEqL.lean)** (2026-12-14): the well-order
of Proposition 2 is Gödel's `<_L` (`Constructible.RealLt`, defined in
`constructible-lean/Constructible/Order.lean` and `Reals.lean`). From `VEqL.{0}` (every set of
`ZFSet.{0}` is constructible) alone it is a strict total well-order of `Dart` whose proper
initial segments are countable. What `V = L` does not yet give in Lean is Addison's theorem
that this order is Σ¹₂ and good; that is the named hypothesis `AddisonDefinability`, a
statement about `RealLt` only (see `../CONSTRUCTIBLE-LEAN.md`, next steps, for what its proof
needs).

| Theorem | Statement |
|---|---|
| `sierpinskiSet_realLt` | `VEqL.{0} →` `{(x, y) ∣ y <_L x}` is a Sierpiński set |
| **`realLt_integrals`** | `VEqL.{0} →` for any atomless probability μ: `∫_x μ{y ∣ y <_L x} = 0`, `∫_y μ{x ∣ y <_L x} = 1` |
| `not_freilingAX_of_VEqL` | `VEqL.{0} →` Freiling's AX fails on Cantor space, with `f x = {y ∣ y ≤_L x}` |
| `AddisonDefinability` | the named hypothesis: Σ¹₂ formulas `ψ` (goodness) and `θ` (graph) for `<_L` |
| **`goodSigma12WellOrder_of_VEqL`** | `VEqL.{0} → AddisonDefinability → GoodSigma12WellOrder`, with order, totality, well-foundedness from `V = L` |
| **`prop2_of_VEqL`** | **Proposition 2 from `VEqL.{0}` + `AddisonDefinability`**: level-2 comparability, ¬DA₂, integrals 0 and 1, CH |

## Build receipt

```
cd large-numbers/freiling-lean
<lean-4.32.2>/bin/lake build        # plain build, no `lake update`, no cache
# Build completed successfully (3079 jobs).   (2026-12-14, with constructible-lean as a path dependency; Mathlib + Foundation from source, about 75 min on 4 cores)
<lean-4.32.2>/bin/lake env <lean-4.32.2>/bin/lean AuditFreiling.lean
```

0 warnings in the seven modules. (The `Constructible` modules it imports are audited separately by `../constructible-lean/AuditConstructible.lean`: 272 constants, 0 non-standard.) The axiom audit ([AuditFreiling.lean](AuditFreiling.lean),
the 2026-12-09 audit metaprogram pointed at these modules; output in
[AuditFreiling.out.txt](AuditFreiling.out.txt)): 201 public constants (188 before `FromVEqL`, 48 before the Σ¹₁
module, 116 before Proposition 2, 178 before MDA₂), all depend on at most
`propext`, `Classical.choice`, `Quot.sound`; 0 non-standard; no `sorry`.

## Not done

Everything in the Freiling note that needs L, forcing or large cardinals (Addison's
definability of `<_L`, the one hypothesis left in Proposition 2 under `V = L`; Theorems 3–5, Question Q and Theorems 8–30) stays on paper: T3/T4 in the Lean checklist.
