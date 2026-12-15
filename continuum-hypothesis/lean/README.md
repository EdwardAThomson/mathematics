# Lean formalisations for the continuum hypothesis work

Kernel-checked Lean 4 proofs of the parts of the CH work that need no
forcing. About 10,000 lines and 590 theorems and lemmas, no `sorry`, and no
axioms beyond Lean's three standard ones (`propext`, `Classical.choice`,
`Quot.sound`). Every project pins Lean 4.32.2 and Mathlib `905b958`.

What is and is not in Lean, result by result:
[`LEAN-COVERAGE.md`](LEAN-COVERAGE.md). The paper notes these files check
are in [`../proofs/`](../proofs/).

**The limit.** Mathlib has no forcing, so no forcing argument is here. All
the continuum pricing routes (`ℵ₂` up to `ℵ_{ω·2+1}`) and the compression
work stay paper proofs, some AI-refereed, none checked by a human. Where a
theorem needs a fact that requires forcing or the internal constructible
universe, that fact is a named hypothesis in the Lean statement, and the
project README says so.

All of the Lean was written by AI models (Claude, and Codex for
`core-lean/FiniteAlephAmalgam.lean`). The kernel, not the author, is what
vouches for it; what a human should check is that each Lean statement
says what the prose claims, and each project README sets the two side by
side.

## Projects

| Project | What it proves | Lines | Theorems | Extra hypotheses |
|---|---|---|---|---|
| [`konig-lean/`](konig-lean/README.md) | König: `cf(2^κ) > κ`, so `𝔠 ≠ ℵ_ω` (and `≠ ℵ_o` for any limit `o` of countable cofinality); `ℵ_{ω+1} ≤ ℵ_ω^ℵ₀` | 102 | 11 | none |
| [`freiling-lean/`](freiling-lean/README.md) | Freiling's axiom AX ↔ ¬CH; Sierpiński: CH ↔ the plane splits into countable vertical and horizontal sections; a Sierpiński set is not measurable and its iterated integrals are 0 and 1; Lusin: analytic sets are measurable; Σ¹₁ ⇒ analytic; Proposition 1 (MDA₁) of the darts note; Proposition 2 and MDA₂ from named hypotheses | 1,564 | 94 | Prop 2: a good Σ¹₂ well-order, or `V = L` plus Addison's theorem; MDA₂: Σ¹₂ sets measurable |
| [`constructible-lean/`](constructible-lean/README.md) | Gödel's `L` built inside Mathlib's `ZFSet`; condensation for reals; **V = L ⇒ CH**; the well-order `<_L` and countable initial segments on the reals | 1,657 | 127 | `V = L` is the hypothesis `VEqL` |
| [`random-real-lean/`](random-real-lean/README.md) | Fair coins on `2^ω`; the 0–1 law for flip-invariant sets (Lemma 0); the null tests of Proposition 3; Theorem 1 step 3 of the random-real note | 478 | 39 | none |
| [`finite-shadows-lean/`](finite-shadows-lean/README.md) | Finite shadows of CH: Hall density lemma, three clouds have load `Θ(√n)` (Theorem 4), two clouds unbounded (Proposition 2) | 647 | 26 | none |
| [`laver-lean/`](laver-lean/README.md) | Laver interleaving Lemma 1: every Laver tree has branches whose codes meet finitely and branches whose codes cover cofinitely; so a nonprincipal ultrafilter's set is not Laver-measured | 614 | 38 | none |
| [`core-lean/`](core-lean/) | No Mathlib. One order step of the finite-`ℵ_n` route (`FiniteAlephAmalgam.lean`); the Lemma M projection lemmas 2.1, 2.2 (`LemmaMProjections.lean`); the chain-name counterexample to Conjecture 5.2 (`RigidChainName.lean`) | 1,094 | 46 | Lemma M: support step `PatchLegal`, discharged in `lemma-m-lean/` |
| [`lemma-m-lean/`](lemma-m-lean/) | Proves `PatchLegal` for countable domains and supports below cardinals above `ℵ₀`, so Lemmas 2.1 and 2.2 hold with no other hypothesis | 124 | 6 | none |
| [`zermelo-levels-lean/`](zermelo-levels-lean/README.md) | Build file for `ZermeloLevels.lean`: each `V_{ω+k}` is defined inside `V_{ω+ω}` at size `387 + 88k`; names lift at cost `5n + 88k + 404` | (below) | | none |
| [`../../large-numbers/rayo-lean-boolos/`](../../large-numbers/rayo-lean-boolos/) | The CH modules live in the naming project they extend: `CHStar.lean` (the 535-symbol sentence holds iff `𝔠 = ℵ₁`, in every transitive powerset-closed family containing ω), the Zermelo naming slope (`PureSetNumerals`, `ZermeloNumerals`, `ZermeloArith`, `ZermeloNaming`, `ZermeloRelNumerals`, with `AbstractNaming`, `AbstractNamingLinear`), and `ZermeloLevels.lean` | 3,991 (CH and Zermelo modules; the two AbstractNaming files are not counted) | 204 | none |

Line and theorem counts are from [`LEAN-COVERAGE.md`](LEAN-COVERAGE.md)
§2c, which counts 10,271 lines and 591 theorems and lemmas across the CH
work; the rows above add up to that total.

The measure side of the CH work is among the most complete parts: the
fair-coin 0–1 law, Lusin's theorem, the non-measurability of Sierpiński
sets and the computation of their two iterated integrals are all in Lean,
and that is what the darts and random-real arguments rest on.

## Building

Each project is a separate Lake package. Use the pinned toolchain and the
committed `lake-manifest.json`; do not run `lake update`.

```
cd continuum-hypothesis/lean/konig-lean && lake build
```

`freiling-lean` depends on `constructible-lean` by relative path, and on
Foundation (pinned) for second-order arithmetic. `lemma-m-lean` builds
`core-lean/LemmaMProjections.lean` as a second library.
`zermelo-levels-lean` builds three modules of
`../../large-numbers/rayo-lean-boolos` without Foundation. The full
`rayo-lean-boolos` package (Foundation and Mathlib) builds everything else.

Each project has an `Audit*.lean` file that prints the axioms of every
public constant; run it with `lake env lean AuditX.lean` after the build.

## Receipts

Each project's README records its original build and axiom audit, and the
audit outputs are committed next to the code (`Audit*.out.txt`). Older
receipts are in [`receipts/`](receipts/) and the reports in
[`reports/`](reports/). These were made in the project's development
repository, where `core-lean/` was `large-numbers/reviews/lean/`,
`receipts/` was `large-numbers/reviews/lean-receipts/`, and the projects
sat next to `rayo-lean-boolos/`; paths in those files use the old layout.

### Rebuild of this public copy, 2026-12-15

Rebuilt from this folder's files (public `main` at `1d49846` plus this
change), with nothing reused from the development repository:

- Toolchain: the `leanprover/lean4` v4.32.2 release tarball from GitHub,
  run through its own `bin/lake`. Committed `lake-manifest.json` files, no
  `lake update`, no Mathlib cache: Mathlib `905b958` and Foundation
  `31bb585` were built from source once, and the other projects reused
  that package directory (all manifests pin the same commits).
- `lake build` succeeded in all ten packages, from empty build
  directories, with 0 warnings and 0 errors: `freiling-lean` (3,087 jobs,
  which also built `constructible-lean` as its path dependency),
  `constructible-lean` (1,706), `konig-lean` (1,686), `random-real-lean`
  (2,985), `finite-shadows-lean` (1,246), `laver-lean` (828),
  `lemma-m-lean` (950), `zermelo-levels-lean` (991), `core-lean` (7), and
  `large-numbers/rayo-lean-boolos` with the nine added modules (1,341).
- Every project's `Audit*.lean`, and the audits in `receipts/`, were run
  again. Their output matches the committed `*.out.txt` files line for
  line, and no public constant uses an axiom beyond `propext`,
  `Classical.choice` and `Quot.sound`.

Logs and audit output: [`receipts/2026-12-15-public-rebuild/`](receipts/2026-12-15-public-rebuild/).
Not re-run: the per-theorem `Audit.lean` lists of the 2026-12-14 and
2026-12-15 receipts (their whole-module `AuditAll.lean` versions were
re-run and agree), and the `Head*` and `Sig*` spot checks from 2026-12-09.
