# Gödel's L in Lean: scoping report and first pass

Written 2026-12-12 by Claude (an AI model), after the Freiling Proposition 2 work
(PR 173) proved Proposition 2 from a *hypothesis*, `GoodSigma12WellOrder`,
because neither Mathlib nor Foundation has `L`. The question was: what can we
do about `V = L`?
Code, receipt and theorem table: [README.md](../constructible-lean/README.md).

## Result

**Gödel's theorem `V = L ⇒ CH` is now in Lean, in hypothesis form.** In
Mathlib's model of set theory `ZFSet`, we define the constructible hierarchy
`L_α` (definable powersets, unions at limits), the class `L`, and the axiom
`VEqL : ∀ x : ZFSet, ∃ α, x ∈ L α`. Then:

```lean
theorem Constructible.constructibleRealsCountableLevel :
    ∀ x ⊆ ω, (∃ θ, x ∈ L θ) → x ∈ L ω₁            -- Gödel's condensation, for reals
theorem Constructible.continuum_eq_aleph1_of_VEqL (hV : VEqL.{u}) : (2 : Cardinal.{u}) ^ ℵ₀ = ℵ₁
theorem Constructible.mk_real_eq_aleph1_of_VEqL (hV : VEqL.{0}) : #ℝ = ℵ₁
```

7 modules, 1,166 lines, 80 theorems and lemmas, Lean 4.32.2 + Mathlib
`905b958` only (no Foundation), 1,703 build jobs, no `sorry`; the audit of all
210 public constants finds only `propext`, `Classical.choice`, `Quot.sound`.
Condensation for reals is a theorem of ZF and is proved outright; `V = L` enters
only at the last step, to say that every real is constructible.

The milestone the coordinator set was "L satisfies V = L and CH". What we
have is the form of it that later work needs (see "Two forms of the
milestone" below). The inner-model form is not done.

## Scoping: reuse or build?

**Schlutzenberg's `farmerss/constructible-universe`** (Apache 2.0, last commit
2026-04-02). 6,434 lines, no `sorry`. It defines `L_γ` relative to an
arbitrary well-order `r` on a type, by a mutual inductive type of *codes*
(rank, formula, variable, parameter list) and a well-founded recursion that
computes an equality relation and a membership relation on codes. So its `L_γ`
is a setoid model, not a `ZFSet`, and nothing in it links to Mathlib's `ZFSet`,
`Ordinal` or `Cardinal`. Proved so far: Extensionality in `L`. Its to-do list
starts with "prove the ZFC + GCH axioms". It pins Lean 4.29.0 and Mathlib
`586d8de` (March 2026), and its lakefile pulls LeanArchitect, checkdecls and
doc-gen4 at `rev = "main"`. We did not try to port it: the gap is structural,
not a version bump. To state CH about `ℝ` you need cardinalities of the levels
and a bridge from "subset of ω in the model" to `Set ℕ`, and in the code model
both would have to be built from nothing.

**Mathlib now has most of what L needs.** At `905b958` it has the von Neumann
hierarchy `ZFSet.vonNeumann` (`V_ o = ⋃_{a<o} 𝒫(V_ a)`, by well-founded
recursion on `Ordinal`), ordinals as sets (`Ordinal.toZFSet`, `ZFSet.rank`,
`IsOrdinal.toZFSet_rank_eq`), cardinalities of sets (`ZFSet.card`,
`card_toZFSet`, `card_powerset`), and indexed unions and ranges of small
families (`ZFSet.iUnion`, `ZFSet.range`). So `L` can be written in the same
shape as `V_`: `L o = ⋃_{a<o} Def (L a)`. That is what we did.

**The design choice that made one pass enough.** A formula is a Lean term
(de Bruijn variables over `∈`, `=`, `¬`, `∧`, `∃`), and satisfaction in a set
`X` is a Lean-level `Prop` with quantifiers over the members of `X`. So
`Def X` is the range of `ZFSet.sep`s indexed by a formula and a list of
parameters, and needs no coding of syntax inside sets. The usual textbook
proof of condensation goes through "`M ⊨ V = L` implies `M = L_β`", which needs
the definable-powerset operation to be defined and proved absolute *inside*
set theory. We avoided that. We take a countable hull `M` closed under three
kinds of operation (Tarski–Vaught witnesses in every `L_γ` whose index is in
`M`, a chosen defining code for each member, and the definable sets those
codes name), and prove directly, by induction on `β`, that the Mostowski
collapse sends `L_β ∩ M` onto `L_β̄` (`collapse_L`). Every step is
Lean-level reasoning about `ZFSet`s; no formula is ever coded as a set.

**Isabelle and Lean 3 for comparison.** Paulson's Isabelle/ZF
`ZF-Constructible` (2003) formalises the relative consistency of AC: `L`
satisfies `V = L`, and `V = L` implies AC. His abstract says the step
`V = L ⇒ GCH` was left out. The Isabelle/ZF `Independence_CH` entry (Gunther,
Pagano, Sánchez Terraf, Steinberg, 2022) and Lean 3's Flypitch (Han, van
Doorn, 2019) get the consistency of CH by forcing a collapse, not from `L`.
We did not find another proof-assistant proof of `V = L ⇒ CH` by condensation.
Our search was short, so this is not a claim of priority.

## What the hypothesis means

`VEqL.{0}` says every set in Mathlib's `ZFSet.{0}` is constructible. Lean
neither proves nor refutes it. Lean's type theory has models built inside ZFC
with inaccessible cardinals, where `ZFSet.{0}` is some `V_κ`, and our `L` is
then `L_κ` of that model. In a model of `V = L`, `V_κ = L_κ`, so `VEqL` holds;
in a model with a non-constructible real it fails. So `VEqL` is a consistent,
non-trivial hypothesis, relative to ZFC plus inaccessibles. Our theorem reads:
whenever it holds, `#ℝ = ℵ₁`. It links to Mathlib's reals through
`Cardinal.mk_real` and the cardinality of `𝒫(ω)` in `ZFSet`.

## Two forms of the milestone

1. **Hypothesis form (done for CH).** `VEqL → CH`. This is what discharging
   `GoodSigma12WellOrder` needs: replace PR 173's ad hoc hypothesis by
   `VEqL.{0}` and prove `VEqL.{0} → GoodSigma12WellOrder`.
2. **Inner-model form (not done).** "`L ⊨ ZF + V = L + CH`" without assuming
   anything: a relative consistency statement. It needs satisfaction relative
   to the class `L` for set-theoretic sentences, and the absoluteness of the
   `L` construction for `L` itself. That is the coded-syntax work we avoided
   above. Nothing downstream in this repository needs it.

## Next steps, in order (each a separate piece of work)

1. **GCH from `V = L`.** The same hull with seed `κ ∪ {x, θ}` has size `κ`,
   fixes every subset of `κ`, and collapses `θ` below `κ⁺`. Expected: a few
   hundred lines on top of `Hull.lean`. Cheap, and it closes the classical
   statement.
2. **A definable well-order `<_L`. Done 2026-12-14** (`Order.lean`, `Reals.lean`,
   tracked separately). `ltAt a` orders `L a` by least level, then the Gödel number of the
   least defining formula, then its parameters in shortlex order of `<_L` at the earlier
   level; `LtL` is the union. Proved: well-founded and total on `L` (`wellFounded_LtL`,
   `LtL_trichotomous`, `LtL_trans`), each `L a` an initial segment; on the reals
   (`RealLt`, via `realSet : (ℕ → Bool) → ZFSet`) every proper initial segment of a
   constructible real is countable (`countable_realLt`, from
   `constructibleRealsCountableLevel`), and under `VEqL` it well-orders all of `ℕ → Bool`
   (`realLt_wellOrder_of_VEqL`). Used in `freiling-lean/FreilingDarts/FromVEqL.lean`:
   from `VEqL.{0}` alone, `y <_L x` is a Sierpiński set, darts at it give iterated
   integrals 0 and 1, and Freiling's AX fails; Proposition 2 itself follows from
   `VEqL.{0}` plus the one named hypothesis `AddisonDefinability` (step 3).
3. **Addison: `<_L` is good Σ¹₂ (the named hypothesis `AddisonDefinability`).** Still
   open, and now a statement about our own `RealLt` and nothing else: one Σ¹₂ formula
   `θ(X, Y)` of Foundation's second-order arithmetic defining `x <_L y`, and one Σ¹₂
   formula `ψ(n, k, X)` whose columns list the reals `<_L x`. What a proof needs, in order:
   (a) reals as codes of countable structures `(ω, E)`, with "`E` is well-founded" as a
   Π¹₁ formula and "`(ω, E) ⊨ φ`" arithmetical, uniformly in a coded `φ`;
   (b) a first-order sentence `σ` (enough of ZF⁻ plus "every set is in some `L_α`") and a
   formula `Φ(x, y)` with: for transitive `M`, `M ⊨ σ` iff `M = L_β` for a limit `β`, and
   then `L_β ⊨ Φ(x, y)` iff `x <_L y`. This is the internal, absolute `L`: coded syntax and
   satisfaction inside sets (or Gödel operations), the bulk of the work;
   (c) Mostowski collapse of a well-founded coded `(ω, E)` onto a transitive `ZFSet`
   (`Collapse.lean` collapses sub-classes of `ZFSet`, not codes);
   (d) then `θ(x, y) := ∃E [E well-founded ∧ (ω, E) ⊨ σ + Φ(x, y), with x, y the reals
   coded at fixed points]`, Σ¹₂; correctness uses (b), (c) and the countable levels already
   proved; and `ψ(n, k, x)` := "the `k`-th element of the least such model below `x` has
   `n`", using `countable_realLt` for existence of a countable `β`.
   Expected size: several thousand lines, at least two separate pieces of work.
4. Optional: the inner-model form "`L ⊨ V = L + GCH`". It falls out of step 3's
   absoluteness work plus relativisation.

## Files

- `constructible-lean/Constructible/Def.lean`: formulas, satisfaction, `Def`.
- `Hierarchy.lean`: `L`, successor and limit laws, transitivity, ordinals in `L`, `VEqL`.
- `Card.lean`: `|L_α| = |α|` for infinite `α`.
- `Godel.lean`: `|L_{ω₁}| = ℵ₁`; `𝒫(ω) ⊆ L_{ω₁} ⇒ CH`.
- `Collapse.lean`: Mostowski collapse, satisfaction under `∈`-isomorphisms, Tarski–Vaught.
- `Condensation.lean`: good hulls; the collapse of `L_β ∩ M` is `L_β̄`.
- `Hull.lean`: countable good hulls exist; condensation for reals; `V = L ⇒ CH`.
- `Order.lean` (2026-12-14): Gödel's well-order `<_L` of `L` (`ltAt`, `LtL`), well-founded and total.
- `Reals.lean` (2026-12-14): `<_L` on `ℕ → Bool`; countable initial segments; under `VEqL` a well-order of all reals.
