# CH\* means CH, in Lean

Written 2026-12-10. Lean target 2 of
[LEAN-COVERAGE.md](../LEAN-COVERAGE.md) §5.

**Result.** Lemma 1 of [CH-AND-NAMING.md](../../proofs/CH-AND-NAMING.md) is now
kernel-checked. The 535-symbol sentence `CH*` of that note's §1, written in
the `SF` syntax of `PureSetNumerals.lean`, has exactly 535 symbols, and it is
true in a universe of sets exactly when the continuum hypothesis holds. The
same goes for the 1,147-symbol formula that names 1 if CH holds and 0
otherwise. This is the first Lean theorem in the repository that mentions the
continuum. No forcing is involved and none is needed: Lean proves the
equivalence, not CH or its negation.

File: [rayo-lean-boolos/RayoBoolos/CHStar.lean](../../../large-numbers/rayo-lean-boolos/RayoBoolos/CHStar.lean)
(751 lines, 39 theorems and lemmas, no `sorry`, no added axioms).

## 1. The statements

`Sat U φ s` is truth of `φ` when quantifiers range over the family `U` of
Mathlib `ZFSet`s and `s` assigns the free variables. `size` is the symbol
count of `ch-naming/ch_formula.py` (atom 3, `¬` 3, `∧` 5, quantifier 4,
`∨` and `→` expanded). `CH` is `Cardinal.continuum = ℵ₁`.

| Lean | Says |
|---|---|
| `size_CHstar` | `size CHstar = 535` |
| `size_nameF` | `size nameF = 1147` |
| `size_subF`, `size_chainF`, `size_finF`, `size_ctblF`, `size_infF` | 21, 92, 149, 306, 45: the rest of the table in CH-AND-NAMING §1 |
| `sat_CHstar_iff` | `Good U → (Sat U CHstar s ↔ CH)` |
| `sat_nameF_iff` | `Good U → U (s 0) → (Sat U nameF s ↔ (CH ∧ s 0 = {∅}) ∨ (¬CH ∧ s 0 = ∅))` |
| `sat_CHstar_univ` | the same over all of `ZFSet` |
| `sat_CHstar_Vωω` | the same over `V_{ω+ω}` |
| `good_vonNeumann` | `V_λ` is good for every limit `λ > ω` |

`Good U` means: `U` is transitive, closed under power set, and contains `ω`.
This is the reading of "a good universe containing ℝ and its power set" used
here. The sentence only looks at `ω`, `P(ω)`, `P(P(ω))` and `P(P(P(ω)))`
(the chain `K` lives in the last), so these three closure conditions are all
it needs.

`ch-naming/lean_alpha_check.py` checks that the Lean formulas are the
script's formulas up to renaming bound variables, so the Lean `CHstar` is the
sentence of the note and not merely one of the same length.

## 2. How the proof goes

Each building block gets a meaning lemma, proved in a good `U`:

- `sat_finF`: `Fin(S)` holds iff `S` is finite (Tarski finiteness: a finite
  set has maximal members by cardinality; for an infinite `S`, the family of
  finite subsets has none).
- `sat_ctblF`: `Ctbl(C)` holds iff `C` is countable. A chain of finite sets
  has at most one member of each size, so it is countable and so is its
  union. Conversely the initial segments of an enumeration form such a chain.
- `sat_infF` and `infinite_of_infM`: `Inf(X)` holds iff `X` is nonempty and
  every element lies in another; that forces `X` infinite (an element of
  maximal rank lies in nothing in `X`), and `ω` satisfies it.
- `chain_union_le`: **the union of a `⊆`-chain of countable sets has at most
  `ℵ₁` elements.** If it had more, take `ℵ₁` of its points and one chain
  member through each; together they cover at most `ℵ₁` points, so some
  point lies outside all of them, and the chain member through that point
  contains all `ℵ₁` chosen points, which is impossible for a countable set.
  This is a little shorter than the paper's argument through a cofinal
  well-ordered subchain.
- `exists_iff_CH`: if `CH*` holds, `P(X)` for an infinite `X` sits inside
  such a union, so `2^ℵ₀ ≤ ℵ₁`. Under CH, take `X = ω` and the initial
  segments of a well-order of `P(ω)` of type `ω₁`.

## 3. What this does and does not show

- It confirms Lemma 1 as stated, with the paper's sentence, for Mathlib's
  model of set theory and for every good part of it, including `V_{ω+ω}`.
  "CH" on the right-hand side is Lean's statement about `ℝ`; Lean proves
  neither it nor its negation.
- It does not touch the forcing propositions 2 to 7 of CH-AND-NAMING (tier
  T3), and it does not show that 535 or 1,147 is minimal.
- The paper's remark that every quantifier of `CH*` can be bounded by
  `V_{ω+4}` is not formalised separately. The `V_{ω+ω}` theorem covers the
  use made of it.

## 4. Build

Lean 4.32.2, the pinned `lake-manifest.json` of `rayo-lean-boolos`, plain
`lake build` (see the PR for the receipt and the axiom audit). All public
theorems of the module use only `propext`, `Classical.choice` and
`Quot.sound`; the size theorems use none.
