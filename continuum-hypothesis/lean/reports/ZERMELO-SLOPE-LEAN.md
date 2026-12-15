# The Zermelo naming slope, machine-checked

Written 2026-12-01. Follow-up 4 of `reviews/RAYO-LEAN-DEFINITIONS-CHECK.md`
(rows 13 and 14), and the open part of `ZERMELO-UNIVERSE-NAMING.md` §1.

## Result

`ZERMELO-UNIVERSE-NAMING.md` Theorem 5 says that for each level `Σ_n` of
naming over `V_{ω+ω}` there are constants with

```
BB_{Σ_n}(ℓ) ≤ Z_n(A·ℓ + C),        Z_n(m) ≤ BB_{Σ_n}(2m + c).
```

Lean now proves this with **`A = 343` for every `n ≥ 2`** and **`A = 367`
for `n = 1`**. No `sorry`, no `native_decide`; the three headline theorems
use only `propext`, `Classical.choice`, `Quot.sound`. `C` and `c` exist
but are not computed.

| Lean name | Statement |
|---|---|
| `zermelo_slope n` | level `Σ_{n+2}`: slope 343 |
| `zermelo_slope_one` | level `Σ₁`: slope 367 |
| `sat_absNum_Vωω` | `Nat(x_j) ∧ numB n j` is true of a set of `V_{ω+ω}` iff the set is `n` |
| `size_numB_le` | `size (numB n j) ≤ 343·log₂ n + 39 + j` |
| `sat_natF` | `natF j` (bounded, 327 symbols) holds iff `x_j` is a von Neumann natural |
| `sat_trF` | the translation of first-order arithmetic into pure `∈` is correct |
| `lev_trF` | it sends `Σ₁` arithmetic to `Σ₁` |
| `absolute_name` | a name in a level, with `Nat(x₀)` added, names the same number absolutely |

Files: `rayo-lean-boolos/RayoBoolos/ZermeloNumerals.lean`,
`ZermeloArith.lean`, `ZermeloNaming.lean`. The whole project builds
(1,331 jobs) on Lean 4.32.2 with the pinned Foundation.

## What was built

1. **`Nat(x)` guard.** `x` is transitive, its elements are transitive, and
   `x` and each element is `∅` or a successor `b ∪ {b}`. Correct in every
   transitive family closed under the needed operations (`Good`), with
   foundation from Mathlib's `ZFSet.mem_wf`. With it, `numB` becomes an
   absolute definition, at a constant cost (327 symbols), so `D` does not
   change.
2. **A chain that stays linear.** Formulas use de Bruijn indices. Each
   binary digit binds one variable and the recursive call is made at index
   `0` again, so the indices never exceed `j + 5`. This is the "alternate
   two variable names" fix; in named form the chain alternates `y, x, y, …`.
   The symbol count per digit is unchanged at 343.
3. **The levels as `NamingClass`es.** `Bdd` is `Δ₀^P` (bounds `∈` and `⊆`).
   `Lev true n` / `Lev false n` are `Σ_n` / `Π_n` of §5a: they contain the
   lower levels, are negations of each other, are closed under `∧`, `∨`,
   `Σ` under `∃` and number-bounded `∀`, `Π` under `∀`. `ZLevel n` is the
   level `Σ_{n+1}` with truth in Mathlib's `V_ (ω + ω)`.
   `Σ₁` arithmetic is expressed by `trF`: `+` and `·` are defined through
   bijections coded as sets of Kuratowski pairs (`c = a + b` iff `a ⊆ c` and
   `c ∖ a` is equinumerous with `b`; `c = a·b` iff `c` is equinumerous with
   `a × b`), and number quantifiers are `Nat`-guarded.

## Conventions to read the numbers by

- **Size** is the symbol count of `ch-naming/ch_formula.py` (the count the
  note uses) **plus the largest variable index**, i.e. the size of the
  variable alphabet, charged once. The abstract theorem only needs finitely
  many formulas of each size; this charge gives that and leaves the paper's
  per-occurrence count alone. The earlier "`+ j` for each occurrence of
  `x_j`" charge would also keep the chain linear (indices are bounded), but
  would add the index sums of each digit's formula to `D`.
- **"Bounded by a number"** in §5a is written `Nat(x) ∧ ∀y ∈ x`. This is a
  syntactic reading of the note's definition.
- **Level 1 is 367, not 343.** `numB`'s doubling formula has two unbounded
  `∀` blocks, so it is `Σ₂`. At level 1 the numeral must be `Σ₁`, and the
  bounded version `dblΔ` costs 24 more symbols per digit. Whether a
  cheaper bounded doubling exists was not looked at.
- **What `N_Γ` counts.** The `NamingClass` reads variables as numbers.
  `absolute_name` shows a level-`n` name, with `Nat(x₀)` added (a constant),
  names the same number as a pure `∈` formula over `V_{ω+ω}`.

## Not done

- `C`, `c` are not computed (they involve the size of the translated
  halting and step formulas).
- No lower bound on `D`; 343 comes from one construction.
- The note's other §5a claims (the Lemma on the two hierarchies,
  Proposition 4, strictness) are untouched.
- `phi6chain` / `sixProgram` over `ZFSet` (out of scope here).

## Checklist (frozen at start; stop after item 4)

- [x] 1. Read `numF`, `NamingClass`, the review rows.
- [x] 2. `Nat(x)` guard; absolute numerals (`sat_absNum_Vωω`).
- [x] 3. Bounded-alphabet chain; `D ≤ 343` with the alphabet charged.
- [x] 4. `Σ_n` instances over `V_{ω+ω}`; Theorem 5 slope in Lean.
- [x] 5. Full build, no `sorry` / `native_decide`, PR.

Stop: done. Any follow-up (computing `C`, a cheaper `Σ₁` doubling) goes in
separate work.
