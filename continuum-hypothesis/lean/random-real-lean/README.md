# Random real: Lemma 0 and the null tests (Lean)

Lean-coverage target 7 of [LEAN-COVERAGE.md](../LEAN-COVERAGE.md) (§5).
Written and built 2026-12-12 by Claude (an AI model). Source note:
[RANDOM-REAL-AND-ULTRAFILTERS.md](../../proofs/RANDOM-REAL-AND-ULTRAFILTERS.md).

Lean 4.32.2 + Mathlib (commit `905b958`, the same as `konig-lean` and `freiling-lean`),
no other dependency. 4 modules, 478 lines, 39 theorems.

## What is proved

Cantor space is `ℕ → Bool` (a point `x` is the set `{i | x i = true}`), and `coin` is the
product of fair coins (`Measure.infinitePi`, the same definition as freiling-lean's `coin`).
`flipFin F`, `tailFlip k`, `flipAll` are the paper's `f_F`, `h_k`, `σ`.

| Theorem | Statement | Paper |
|---|---|---|
| `measurePreserving_flipBy` | every bit flip (any set of positions) preserves `coin` | §0 |
| `flipFin_preimage_cylinder` | flipping where `a, b` differ carries `[b]` back to `[a]` | Lemma 0 proof |
| `measure_inter_cylinder_eq_mul` | a flip-invariant `C` is independent of every measurable cylinder | Lemma 0 proof |
| **`zero_or_one_of_flipInvariant`** | **Lemma 0**: `μ` a probability measure preserved by finite flips, `C` measurable, `μ(C Δ f_F⁻¹C) = 0` for all finite `F` ⇒ `μ C = 0 ∨ μ C = 1` | Lemma 0 |
| `zero_or_one_of_flipInvariant₀`, `coin_zero_or_one` | the same for null-measurable `C`; the fair-coin case | Lemma 0 |
| `not_flipInvariant_of_complement_swap` | no measurable `B` is flip-invariant with `σ⁻¹B = Bᶜ` a.e. (it would have measure ½) | Thm 2(b) |
| **`coin_inter_finite_eq_zero`**, **`coin_diff_finite_eq_zero`** | **Prop 3 null tests**: for infinite `X`, `{x : X ∩ x finite}` and `{x : X ∖ x finite}` are null | Prop 3 |
| `coin_ae_splits` | for any countable family of infinite sets, a.e. `x` splits all of them | Prop 3 |
| `tailFlip_preimage_prefixCyl`, `lt_of_tailFlip_true/false` | `h_k` fixes `[s]`; `y ∩ h_k(y) ⊆ k`, `ω ∖ (y ∪ h_k(y)) ⊆ k` | Thm 1 Step 3 |
| `coin_tailFlip_inter_pos`, `exists_tailFlip_pair` | `μ(C ∩ [s]) > ½μ[s]` ⇒ `C ∩ h_k⁻¹C ∩ [s]` has positive measure, so some `y, h_k(y) ∈ C` | Thm 1 Step 3 |
| `not_of_tailFlip`, `not_complement_of_tailFlip` | such a `C` cannot lie inside a family closed under `∩` with no finite member (or its dual) | Thm 1 Step 3 |

Lemma 0 is proved for any probability measure preserved by the finite flips, not only for
fair coins: the proof only uses that the flips act transitively on the strings of each
length and preserve the measure. The proof follows the paper: equal mass of `C` on every
cylinder of a given length, hence `μ.restrict C = μ(C) • μ` on the π-system of measurable
cylinders (Mathlib's `ext_of_generate_finite`), hence `μ(C) = μ(C)²`. It does not go
through Kolmogorov's 0–1 law, which needs tail-measurable sets; a flip-invariant set is
only tail-measurable up to null sets.

## What stays on paper

"Random over a model `M`", forcing, Shoenfield absoluteness (Steps 1–2 of Theorem 1), the
forcing theorem in Theorem 2, and the Lebesgue density step that picks `s` in Theorem 1
Step 3. The Lean statements are the measure theory and combinatorics those arguments rest on.

## Build receipt

```
cd large-numbers/random-real-lean
<lean-4.32.2>/bin/lake build        # plain build, no `lake update`, no cache
# Build completed successfully (2985 jobs).  0 warnings. (Mathlib import closure from source, about 45 min on 4 cores)
<lean-4.32.2>/bin/lake env <lean-4.32.2>/bin/lean AuditRandomReal.lean
```

The axiom audit ([AuditRandomReal.lean](AuditRandomReal.lean), output in
[AuditRandomReal.out.txt](AuditRandomReal.out.txt)) walks every constant in the
`RandomReal` modules: 62 constants, only `propext`, `Classical.choice`, `Quot.sound`;
**0 non-standard axioms**, no `sorry`.
