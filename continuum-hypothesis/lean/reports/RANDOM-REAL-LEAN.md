# Random real 0–1 lemma in Lean: report (2026-12-12)

Lean target 7 of [LEAN-COVERAGE.md](../LEAN-COVERAGE.md) §5 is done:
[random-real-lean/](../random-real-lean/README.md), Lean 4.32.2 + Mathlib 905b958, 4 modules,
478 lines, 39 theorems, 0 non-standard axioms (62 constants audited).

In Lean, from [RANDOM-REAL-AND-ULTRAFILTERS.md](../../proofs/RANDOM-REAL-AND-ULTRAFILTERS.md):

1. **Lemma 0** (`coin_zero_or_one`): a measurable subset of 2^ω that every finite flip fixes
   up to a null set has fair-coin measure 0 or 1. Proved for any probability measure
   preserved by finite flips (`zero_or_one_of_flipInvariant`).
2. **Theorem 2(b), measure part**: no set is both flip-invariant and swapped with its
   complement by `σ`.
3. **Proposition 3, null tests**: for infinite `X`, almost every `x` meets `X` and misses
   `X` infinitely often; for a countable family, almost every `x` splits every member.
4. **Theorem 1, Step 3**: the tail flip `h_k`, the positive-measure intersection and the
   finite-intersection contradiction.

Not in Lean: forcing, "random over M", Shoenfield absoluteness, the density step. These are
the T3 part of the line.
