# Finite shadows of CH: Theorem 4, Lemma 1 and Proposition 2 (Lean)

Lean-coverage target 5 of [LEAN-COVERAGE.md](../LEAN-COVERAGE.md) (§5).
Written and built 2026-12-14 by Claude (an AI model). Source note:
[FINITE-SHADOWS-OF-CH.md](../../proofs/FINITE-SHADOWS-OF-CH.md) (§2 Lemma 1, §4 Proposition 2,
§7 Theorem 4).

Lean 4.32.2 + Mathlib (commit `905b958`, the same as `konig-lean` and `random-real-lean`),
no other dependency. 3 modules, 647 lines, 26 theorems and lemmas. No `sorry`, no added
axioms, and no unproved hypotheses: every theorem below is unconditional.

## The finite model

`Pencils P ι L` is a cloud system: centres indexed by `ι`, `line i p` the line through
centre `i` and the point `p`, `ok i p` whether `p` may go to centre `i` (in the plane,
`p ≠ c_i`). A slot is a pair `(i, ℓ)`. `Splits S F k` says some assignment of the points of
the finite set `F` to allowed centres puts at most `k` points in every slot, so the
note's least load `k_m(F)` is the least `k` with `Splits S F k`.

Concrete planes, over any field `K` (instantiated at `ℝ`):

* `threeClouds K`: centres `∞_x` (vertical lines, named by `x`), `∞_y` (horizontal lines,
  named by `y`) and the origin (`x = 0` is `none`, `y = r x` is `some r`).
* `finiteClouds c`: clouds around finitely many points `c i ∈ K²`; the line through `c`
  and `p` is `none` (horizontal) or `some (Δx/Δy)`.

The encodings are checked against geometry: `line0_eq_iff`, `line1_eq_iff`,
`line2_eq_iff` and `pencilLine_eq_iff` say that two points get the same slot iff they lie
on one line through that centre.

## What is proved

| Theorem | Statement | Paper |
|---|---|---|
| **`splits_iff_density`** | **Lemma 1 (Hall)**: `F` splits with load `k` iff every set `T` of slots traps at most `k·#T` points (points all of whose slots are in `T`). So the least load is the ceiling of the largest Hall density. Proof: Mathlib's Hall marriage theorem on `k` copies of each slot. | §2 |
| `splits_of_two_pencils` | If two centres separate the points of `F` (no two share both lines; in the plane, `F` avoids the line `c₁c₂`), then `#F ≤ 4k²` gives load `≤ k`, i.e. load `≤ ⌈√n/2⌉`, for any number of centres. | §7, "upper bound for every m ≥ 2" |
| `three_clouds_upper` | every finite `F ⊆ K²` with `#F ≤ 4k²` splits among `∞_x, ∞_y, O` with load `≤ k` | §7 |
| `card_grid`, **`grid_splits_le`** | the multiplicative grid `{(2^i, 2^j) : i, j < t}` has `t²` points, and every split among the three clouds has load `k` with `t² ≤ k(4t − 1)` | Theorem 4, lower bound |
| **`three_clouds_theta_sqrt`**, `real_three_clouds_theta_sqrt` | **Theorem 4**, `f₃(n) = Θ(√n)`: every `n`-point set splits with load `k` once `n ≤ 4k²`, and for `n ≥ 1` some `n`-point set forces `n < 16k²`. So `√n/4 < f₃(n) ≤ ⌈√n/2⌉`. Over any field of characteristic 0, and over `ℝ`. | Theorem 4 |
| **`prop2_two_clouds`** | **Proposition 2**: if every `d ≤ 2t` divides `N + 1` (that is, `lcm(1,…,2t) ∣ N+1`), there are `t²` points of `{0,…,N}²` on which every split between the clouds around `(−1,−1)` and `(N,−1)` has load `k ≥ t/2` | §4 |
| `two_clouds_grid_unbounded` | so the two-cloud load on integer grids is unbounded (take `N + 1 = (2t)!`) | §4 |

## What stays on paper

* **Projective invariance.** Theorem 4 is proved in the frame `(∞_x, ∞_y, O)`. The note
  moves it to every non-collinear triple of centres by a collineation; that step is not
  in Lean. The upper bound does not need it: `splits_of_two_pencils` holds for any
  centres once two of them separate `F`.
* **The exact grid load.** The script finding that the grid load is exactly
  `⌈t²/(4t−1)⌉` (for t = 4, 8, …, 48) is script-only. Lean proves `≥` for every `t`.
* **The rate in Proposition 2.** `k₂ ≥ (1/4 − o(1)) ln N` along `N + 1 = lcm(1,…,2t)` needs
  `ln lcm(1,…,n) ∼ n` (prime number theorem); Lean proves the bound in terms of `t` and
  that the load is unbounded.
* Theorems 3, 5 and 6 of the note.

## Build receipt

```
cd large-numbers/finite-shadows-lean
<lean-4.32.2>/bin/lake build        # plain build, no `lake update`, no cache
# Build completed successfully (1246 jobs).  0 warnings.
# (Mathlib import closure from source: about 10 min on 4 cores, 2026-12-14)
<lean-4.32.2>/bin/lake env <lean-4.32.2>/bin/lean AuditFiniteShadows.lean
```

The axiom audit ([AuditFiniteShadows.lean](AuditFiniteShadows.lean), output in
[AuditFiniteShadows.out.txt](AuditFiniteShadows.out.txt)) walks every constant in the
`FiniteShadows` modules: 62 constants, only `propext`, `Classical.choice`, `Quot.sound`;
**0 non-standard axioms**, no `sorry`.
