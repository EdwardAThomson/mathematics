# Splitting reals and nameable ultrafilters

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](README.md).

Written 2026-11-30. Follow-up 1 of `RANDOM-REAL-AND-ULTRAFILTERS.md`
(PR #67, Remark 6), and the `𝔯` question of `NAMEABLE-ULTRAFILTER-CICHON.md`
(PR #70, Prop 4). Checklist: `SPLITTING-REAL-AND-ULTRAFILTERS-CHECKLIST.md`
(frozen, three passes). Background: `NUMEROSITY-AND-CH.md` §2.4
(Conjecture 11), `LAVER-COMPLEMENTATION.md` Thm 5,
`DOMINATING-REAL-KILLS-ULTRAFILTERS.md`.

## Plain-language summary

A *nameable ultrafilter* is a rule, given by a short formula (`Δ¹₂(a)`),
that sorts every set of whole numbers into "big" or "small" in a
consistent way. A real `x` *splits* a universe `L[a]` if it cuts every
infinite set of `L[a]` into two infinite pieces. Every real we already
knew to destroy nameable ultrafilters (Cohen, random, Silver, Mathias,
Laver, Hechler) splits `L[a]`. The question for this thread was: is
splitting by itself enough?

**What we found.**

1. **A splitting real kills nameable ultrafilters whenever it comes with
   a "flip" symmetry** (Theorem A). The symmetry is a way to swap the
   world in which the real is `x` for the world in which it is
   (essentially) the complement of `x`, without changing the universe.
   The formula cannot tell the two apart, so it would have to call both
   `x` and its complement "big". This one argument covers Cohen, random,
   Silver and Mathias reals. It is Schilhan's mechanism (his Thms 6.1–6.3,
   which use weak homogeneity), packaged as one criterion. We also show
   that any real with such a symmetry is automatically a splitter
   (Prop 3). So the residual question is about **splitting reals with no
   symmetry**.
2. **The `𝔲 < 𝔰` model is not a counterexample** (Prop 4). It keeps the
   old ultrafilter, and an old ultrafilter that survives rules out every
   splitter, over every `L[a]` in that model. The same goes for the Sacks
   and Miller models. A counterexample has to be a model where no
   inner-model ultrafilter survives, so it is also a counterexample to
   local Conjecture 11 (Prop 5).
3. **The older proof method cannot work here** (Prop 6). The Laver and
   dominating kills worked by finding, inside one "piece" of the
   ultrafilter, a pattern that no ultrafilter can contain. For splitting
   reals that pattern can sit inside an ultrafilter (the density-one
   sets, or trees that omit at most one point per block). Any proof has to
   use symmetry, or something new.
4. **What a counterexample would look like** (Theorem 7). If an old
   *nameable* ultrafilter survives "up to a small-set ideal" with a fixed
   simple presentation (for example, up to sets of density zero), the
   resulting ultrafilter is still nameable. A
   splitting real is compatible with this only if the ideal contains a
   sparse set that meets every old subset of some old big set. That turns
   the hunt for a counterexample into a concrete preservation problem
   for a forcing.
5. **Side job done:** the measure-algebra fact behind PR #67 Prop 4(c) is
   proved here from two classical theorems (disintegration of measures,
   and the measure-isomorphism theorem), without needing Fremlin. So PR
   #67's parameter census in `L[r]` is now unconditional (Prop 8).

**Verdict.** The splitting test is **not settled**. It is now reduced to
*rigid* splitting reals, meaning ones with no flip symmetry in any
cone. A positive answer needs a new idea for those. A negative answer
needs a forcing that preserves an old ultrafilter up to a small ideal
while adding a splitter. Conjecture 11 is neither confirmed nor refuted.
Everything here is **[paper]**. Codex job J21 (report
`reviews/reports/J21-splitting-real.md`, PR 130) refereed it: 5 HOLDS, 3
FIX, 0 FAILS, plus one FIX outside the brief. All four FIXes are applied
in this file (2026-12-01) and marked *(Codex J21 …)* where they land.

Tags: **proved** (self-checked only), **source** (statement read),
**classical** (standard, recalled), **recalled** (not checked), **open**.

## 0. Set-up

`M = L[a]`, `a` a real. For `y ⊆ ω`, `y^c = ω ∖ y`. `y =* z` means the
symmetric difference is finite. A real `x` **splits** `X` if `X ∩ x` and
`X ∖ x` are both infinite. It **splits `M`** if it splits every infinite
`X ∈ M`. `U` always denotes a nonprincipal ultrafilter on `ω`, and
`φ(·, a)` a `Σ¹₂` formula defining it. As noted in PR #67, `Σ¹₂(a)` and
`Δ¹₂(a)` ultrafilters are the same thing.

Known kills, used as black boxes:

- If `ω₁^{M} < ω₁`, there is a Cohen real over `M`, and it kills every
  `Δ¹₂(a)` ultrafilter (PR #66 Prop 4; Schilhan Cor 6.4) **[proved/source]**.
- A real dominating `ω^ω ∩ M` kills them (PR #66 Thm 3) **[proved]**.
- A real random over `M` kills them (PR #67 Thm 1; Schilhan Cor 6.4)
  **[proved/source]**.

## 1. Pass 1: reductions and the symmetric kill

**Lemma 1 (reduction to `M[x]`). [proved]** Suppose `U` is a `Δ¹₂(a)`
ultrafilter in `V` defined by `φ(·, a)`, and `x ∈ V` splits `M`. Then:

(a) In `N = M[x]`, `φ(·, a)` defines the ultrafilter `U ∩ N`. So
`N` itself is a model with a `Δ¹₂(a)` ultrafilter and a real splitting
`M`.

(b) `U₀ := U ∩ M` belongs to `M`, is an ultrafilter of `M`, and is
`Δ¹₂(a)` in `M` via the same `φ`. It does not generate `U`.

(c) `ω₁^M = ω₁`. Let `y` be whichever of `x`, `x^c` belongs to `U`
(both split `M`, and exactly one is in `U`). Then `y` lies in a single
Shoenfield piece `B = p[T↾α]` of `φ`: an analytic set coded in `M` with
`B ⊆ U`. *(Codex J21 item 1: the earlier wording put `x` itself in the
piece, which needs `x ∈ U`.)*

*Proof.* (a) and (b): `N` and `M` are inner models containing all
ordinals, so `φ` is absolute between each of them and `V` for their
reals (Shoenfield). So the elements of `N` that `φ` puts in `U` form,
in `N`, a family with the finite-intersection property containing `X` or
`X^c` for each `X`, i.e. an ultrafilter of `N`. The same holds for `M`,
and `U₀ = φ^M ∈ M`. If `U₀` generated `U`, then `x` or `x^c` would
contain some `A ∈ U₀` modulo finite, so `x` would not split `A`. (c): the
first black box (Schilhan Cor 6.4) gives `ω₁^M = ω₁`. Choose `y ∈ {x, x^c}`
with `y ∈ U`; then apply the step from PR #67 Thm 1 Step 1 to `y`: the
countable witness sequence for `φ(y, a)` in `V` is bounded below the
shared `ω₁`, giving a countable rank cut `α < ω₁ = ω₁^M`, and the piece
`p[T↾α]`, coded in `M`, is contained in `U` by the tree representation. ∎

So the splitting test only ever concerns models of the form `L[a][x]`.
This reduction uses only Shoenfield. *(Codex J21, outside the brief: an
earlier sentence here said that by Vopěnka's theorem `L[a][x]` is a
generic extension of `L[a]`. That is not what Vopěnka gives: it gives a
generic over the relevant `HOD` of the ambient model, which need not be
`L[a]` (Jech Thm 15.46). The claim is deleted.)* Reading the test as a
question about forcings in `L[a]` that add a splitting real (as the flip
criterion below and the forcing candidates of §2 do) therefore covers
only those `L[a][x]` presented as set-generic extensions of `L[a]`; that
is an **added hypothesis**, not a theorem. (Theorem A itself already
assumes an `M`-generic filter, so it is unaffected.) Props 4–5 and the later set-forcing constructions do
not need the deleted identification.

**Definition.** Let `P ∈ M` be a forcing and `ẋ` a `P`-name for a subset
of `ω`. Say `(P, ẋ)` has a **flip symmetry** if for every `p ∈ P` there
are `q, q' ≤ p` and an isomorphism `ι ∈ M` from the cone `P↾q` onto the
cone `P↾q'` such that, for every `G` that is `M`-generic below `q`,

    ẋ[ι[G]] =* ẋ[G]^c.

(Since `ι ∈ M`, the generic `ι[G]` gives the same model:
`M[ι[G]] = M[G]`.)

**Theorem A (flip symmetry kills). [proved; mechanism = Schilhan
Thms 6.1–6.3, source]** Suppose `(P, ẋ)` has a flip symmetry over
`M = L[a]`.

(a) If `G` is `M`-generic for `P`, then in `M[G]` no nonprincipal
ultrafilter is definable, by any formula, from parameters in `M`.

(b) If `V` contains an `M`-generic filter for `P`, there is no
`Δ¹₂(a)` nonprincipal ultrafilter in `V`.

*Proof.* (a) Suppose `p₀ ∈ G` forces "`φ(·, m)` defines a nonprincipal
ultrafilter `U̇` and `ẋ ∈ U̇`" (if it forces `ẋ^c ∈ U̇`, use the name
`ẋ^c`, which has the same flip symmetry). Take `q, q' ≤ p₀` and `ι` as
in the definition. Let `H` be `M`-generic below `q` (in some extension),
and `H' = ι[H]`, which is generic below `q'`. Both contain `p₀`. In the
single model `M[H] = M[H']` the formula `φ(·, m)` defines one ultrafilter
`U`. Since `p₀ ∈ H`, `ẋ[H] ∈ U`; since `p₀ ∈ H'`, `ẋ[H'] ∈ U`. But
`ẋ[H'] =* ẋ[H]^c`, and `U` is nonprincipal. Contradiction. So no
condition forces the statement, and (a) holds.

(b) If `φ(·, a)` is `Σ¹₂` and defines an ultrafilter in `V`, then by
Lemma 1(a) applied to `N = M[G]` it defines one in `M[G]`, which (a)
rules out. ∎

**Corollary 2 (the instances). [proved]** Each of the following has a
flip symmetry over any `M`, so a generic for it over `L[a]` kills every
`Δ¹₂(a)` ultrafilter:

| forcing | name `ẋ` | `q, q', ι` for a given `p` |
|---|---|---|
| Cohen | the generic set | `q = q' = p`; `ι` flips every bit at positions `≥ |p|` |
| random | the generic set | `p` a positive Borel set; pick `s` with `μ(p ∩ [s]) > ½μ[s]`, `k = |s|`; `q = p ∩ h_k⁻¹p ∩ [s]`, `ι = h_k` (flip bits `≥ k`), `q' = h_k[q] ⊆ p` |
| Silver | parity real `t(n) = |{i < n : g(i) = 1}| mod 2` | `q = q' = p`; `ι` flips one bit `f ∉ dom p`; `t` changes exactly on `(f, ∞)` |
| Mathias | parity real `t(n) = |m ∩ n| mod 2` | `p = (s, A)`, `b < c` the two least elements of `A`; `q = (s ∪ {c}, A ∖ (c+1))`, `q' = (s ∪ {b, c}, A ∖ (c+1))`; `ι(t, B) = (t ∪ {b}, B)` |

*Checks.* Random: `q > 0` because `h_k` preserves `μ` and maps `[s]` to
itself, so `μ(q) > 0`; and `h_k(y) =* y^c`. Silver: `ι(p) = p` since `f`
is free; `ι` is an automorphism of Silver forcing (it flips the value at
`f` in every condition that decides `f`). Mathias: conditions below `q` have
stems containing `s ∪ {c}` but not `b`, so `(t, B) ↦ (t ∪ {b}, B)` is an
order isomorphism of the two cones; the new generic is `m ∪ {b}`, and
`|m ∩ n|` changes parity exactly for `n > b`. In every row `ι ∈ M`. ∎

Comparison with what is already written:

- Random: this is a shorter proof of PR #67 Thm 2. It needs no 0–1 law.
  It also answers `LAVER-COMPLEMENTATION.md` follow-up 3 ("a single
  splitting `F` for random forcing"): `h_k` is the flip, used in forcing
  form.
- Cohen, random, Silver: Schilhan's Thms 6.1–6.3 **[source]** use weak
  homogeneity plus exactly these flips (for Silver, the same parity map).
- Mathias: also killed by PR #66 (Mathias reals dominate) and by PR #64
  Thm 5. The flip above is a third route.
- Laver and Hechler: not covered. Inserting a point into a Laver real
  needs two Laver trees to share a Laver subtree, which can fail
  (successor sets can be disjoint). They are already handled by PR #66.

**Proposition 3 (a flip-symmetric name is a splitter). [proved]** If
`(P, ẋ)` has a flip symmetry, then `P` forces that `ẋ` splits every
infinite `X ∈ M`.

*Proof.* If some `p` forced `X ⊆* ẋ`, take `q, q' ≤ p` and `ι`. For `G`
generic below `q`, both `ẋ[G]` and `ẋ[ιG] =* ẋ[G]^c` contain `X` modulo
finite (both `G` and `ιG` contain `p`). So `X` is finite. The case
`p ⊩ X ∩ ẋ =* ∅` is the same with complements. ∎

So Theorem A is exactly "a splitting real that comes with a flip
symmetry kills". This makes PR #70's heuristic precise: every known kill
of this kind uses a symmetry, and the open case is a splitter `x` such
that no forcing presentation of `M[x]` has a flip symmetry for any name
of a splitter.

## 2. Pass 2: the counterexample side

**Proposition 4 (`𝔲 < 𝔰`, Sacks and Miller models are not
counterexamples). [proved, given the source statements in PR #70]** In
each of the models in PR #70 Thm 2 (built over `L`, with an `L`-P-point
`U₀` generating an ultrafilter `U`), **no real splits `L[a]`, for any
real `a`.**

*Proof.* `U₀ ∈ L ⊆ L[a]`. If `x` splits `L[a]`, it splits every
`A ∈ U₀`. But `x ∈ U` or `x^c ∈ U`, and `U` is generated by `U₀`, so some
`A ∈ U₀` is almost contained in `x` or in `x^c`, so `x` does not split
`A`. ∎

In the `𝔲 < 𝔰` model this is no accident. There `𝔰 = ℵ₂`, so the
forcing adds *unsplit* reals: reals not split by any ground set. That is
the opposite of a splitter. The model has `𝔯 ≤ 𝔲 = ℵ₁` **[classical]**, which is
consistent with Prop 4 (Prop 4 is the sharper, local statement). So the `𝔲 < 𝔰` model passes the
splitting test vacuously, and it is not a counterexample.

**Proposition 5 (shape of any counterexample). [proved]** Suppose `V`
has a `Δ¹₂(a)` ultrafilter `U` and a real `x` splitting `L[a]`. Then,
with `M = L[a]` and `N = M[x]`:

1. `N` is also such a model (Lemma 1), and `ω₁^M = ω₁`.
2. No real of `N` is Cohen, random, or dominating over `M`. No real of
   `N` is generic over `M` for any forcing with a flip symmetry (Thm A).
3. `U₀ = U ∩ M` is a `Δ¹₂(a)`-in-`M` ultrafilter of `M` that does not
   generate `U`. More strongly, **no** ultrafilter of `M` generates an
   ultrafilter in `V`, by the argument of Prop 4. So local Conjecture 11
   fails at `a`.

Item 3 is the converse of PR #67 Remark 6. **The splitting test is
equivalent to the "splitting part" of local Conjecture 11.** No
counterexample can come from a model with a surviving inner-model
ultrafilter. This rules out every model in which nameable ultrafilters
are currently known to exist.

**Proposition 6 (the piece method cannot work). [proved]** Write
`S_X = {y : y does not split X}` (Borel, coded wherever `X` is), and let
`I_split` be the σ-ideal generated by the `S_X`, `X ∈ [ω]^ω`.

(a) In the setting of Lemma 1(c), the piece `B ∋ y` (with `y ∈ {x, x^c}`
the side in `U`) is `I_split`-positive in `M`. That is, `M` cannot cover `B` by countably many `S_X`.

(b) But being `I_split`-positive does not stop an analytic family from
lying inside an ultrafilter. Two Borel examples, coded in `L`:

- `D = {y : y has asymptotic density 1}`, a filter.
- `[T] = {y : |I_j ∖ y| ≤ 1 for all j}`, where `I_j` are consecutive
  intervals with `|I_j| → ∞`. `T` is a *splitting tree*: every node has,
  for all large `n`, extensions taking each value at `n`. Any finitely
  many branches meet in all but finitely many of the `I_j`, so `[T]`
  generates a filter.

*Proof.* (a) "`B ⊆ ⋃_n S_{X_n}`" is `Π¹₁` in the codes, so absolute. In
`V` it would put `y ∈ S_{X_n}` for some `X_n ∈ M`, but `y` splits `M`. (b) For `D`: given
countably many infinite `X_n`, choose a density-zero set `z` with `z ∩ X_n`
and `X_n ∖ z` both infinite for every `n` (diagonalise, taking sparse
points). Then `ω ∖ z ∈ D` splits every `X_n`. For `[T]`: same, removing
at most one point per block. ∎

So the strategy of PR #64 and PR #66 (show that the piece contains the
body of a condition, then show no such body lies inside an ultrafilter)
breaks down at its second step for splitting reals. A proof has to use
that `U` is an ultrafilter, not only that each piece has the
finite-intersection property. Example (b) also shows where symmetry can
fail. `[T]` and its flip-mirror `{y : |I_j ∩ y| ≤ 1}` are both splitting
trees, but they share no splitting subtree. So for Shelah's splitting
forcing (conditions: splitting trees) the flip trick of Cor 2 does not
obviously apply in every cone. This makes it the natural first candidate
for a rigid splitter **[open: whether splitting forcing adds Cohen,
random or dominating reals over `L` was not checked here]**.

**Theorem 7 (twisted survival). [proved]** Let `U₀ ∈ M` be an
ultrafilter of `M`, and `I ∈ M` a code for an analytic ideal on `ω`
containing `Fin` with `U₀ ∩ I = ∅` in `M`. Put

    F_I = {X ⊆ ω : ∃ A ∈ U₀ (A ∖ X ∈ I)}.

(a) Assume in addition that `U₀` has a `Σ¹₂(a)` definition in `M`, and let
`c` be the real coding `I`. Then `F_I` is `Σ¹₂(a, c)`, and if `F_I` is an
ultrafilter in `V`, it is a `Δ¹₂(a, c)` ultrafilter. For the exact
`Δ¹₂(a)` conclusion, require also that `I` has a parameter-free analytic
presentation, or that a suitable code `c` is a `Σ¹₂(a)` singleton.
*(Codex J21 item 7. The earlier statement had no definability hypothesis
on `U₀` and no ideal parameter, and is false as stated: with `V = M = L`
and `I = Fin`, `F_I = U₀` for every nonprincipal ultrafilter of `L`, of
which there are uncountably many, but only countably many lightface
formulas.)* In the application, the relevant hypotheses are a fixed
arithmetic presentation of the ideal (density zero, summable) and a
canonical ground recursion defining `U₀`.

(b) If `F_I` is an ultrafilter in `V` and `x ∈ V` splits `M`, then there
are `A ∈ U₀` and `z ∈ I` (in `V`) such that `z ∩ X` is infinite for every
infinite `X ⊆ A` with `X ∈ M`.

(c) If `I = Fin`, (b) is impossible. So the twist by a nontrivial ideal
is essential.

*Proof.* (a) `A ∈ U₀` means `A ∈ L[a]` together with the ground
`Σ¹₂(a)` definition of `U₀`; both transfer from `M` to `V` by Shoenfield.
`A ∖ X ∈ I` is `Σ¹₁(c)`. So `F_I` is `Σ¹₂(a, c)`, and an ultrafilter
that is `Σ¹₂` is `Δ¹₂` in the same parameters (complement). (The good
well-order of `M` alone does not define an arbitrary `U₀`, nor remove the
code `c` from the parameters.) `F_I` is a filter: if `A ∖ X ∈ I`
and `A' ∖ X' ∈ I`, then `(A ∩ A') ∖ (X ∩ X') ∈ I` and `A ∩ A' ∈ U₀`. It is
proper and nonprincipal because each `A ∈ U₀` stays outside `I` in `V`
(`A ∈ I` is `Σ¹₁` in `A` and the code, so absolute), and `Fin ⊆ I`. (b) Say `x ∈ F_I` (otherwise use
`x^c`, which also splits `M`), with `A ∖ x ∈ I`, `A ∈ U₀`. Put `z = A ∖ x`.
For infinite `X ⊆ A` in `M`, `X ∖ x ⊆ z`, and `X ∖ x` is infinite since `x`
splits `X`. (c) `z` finite would make `X ∖ x` finite. ∎

*Remark (Codex J21 item 7).* The hitting condition in (b) only supplies
infinitely many points of `X` on the `I`-small side `z`. That the other
side `X ∩ x` is also infinite is a separate requirement, and the
discussion below needs it stated separately for each `X`.

The natural instance is `I = Z`, the ideal of density-zero sets (fixed
arithmetic presentation), with `U₀ ⊇ D ∩ M` and `U₀` given by a ground
`Σ¹₂(a)` recursion, so that Thm 7(a) applies. Then `U₀ ∩ Z = ∅` automatically, and `F_Z` is "`U₀` up to
density zero". A counterexample of this shape needs a proper forcing over
`L` that does two things:

- **adds** a density-zero set meeting every infinite constructible subset
  of some `A ∈ U₀`, and (separately) missing infinitely many points of each
  such subset (then `x = ω ∖ z` splits those sets, and more is needed
  for all of `L`),
- **preserves** "`U₀` generates modulo `Z`". That is, for every new real
  `Y` some `A ∈ U₀` has `A ∩ Y ∈ Z` or `A ∖ Y ∈ Z`.

Neither half is ruled out by anything above. Theorem A forbids flip
symmetry, and Theorem 7(b) shows that the preserved object cannot be an
ordinary ultrafilter. Whether a real can be "new modulo `Fin`" but
"old modulo `Z`" in this strong sense is a P-point-preservation problem
for the quotient `P(ω)/Z`. This is the precise target for a
counterexample thread **[open]**.

*Why the naive twist is not obviously dead.* A natural attempt to
destroy `F_Z` is the parity real of `z`, `Y(n) = |z ∩ n| mod 2`. But if
`z` puts its points in adjacent pairs `{m, m+1}`, `Y` differs from `∅`
only on the single points `m`. Then `Y ∈ Z`, and `Y` is decided. So the
hitting real alone does not produce a `Z`-splitter **[proved, elementary]**.

## 3. Pass 3: the quotient fact, and the verdict

**Proposition 8 (PR #67 Prop 4(c), now unconditional). [proved, from
classical ingredients]** Let `r` be random over `L` and `s ∈ L[r]` a
real. Either `s` constructs `r` (`L[s] = L[r]`), or `L[r]` contains a real
that is (fair-coin) random over `L[s]`.

*Proof.* `s = f(r)` for a Borel `f` coded in `L` **[classical: names for
reals in random forcing are Borel functions]**. Let `ν = f_*μ`. Then `s`
is `ν`-random over `L` (if `N` is `ν`-null and coded in `L`, then
`f⁻¹N` is `μ`-null, coded in `L`, and `r ∉ f⁻¹N`). In `L`, disintegrate
`μ` along `f`: there is a Borel family `y ↦ μ_y` of probability measures,
with `μ_y` concentrated on `f⁻¹(y)` and `μ(E) = ∫ μ_y(E) dν(y)`
**[classical: Rokhlin disintegration]**.

*Step 1: `r` is `μ_s`-random over `L[s]`.* Let `N ∈ L[s]` be a
`μ_s`-null Borel set. `L[s]` is a `ν`-random extension of `L`. By the
truth lemma choose a condition in the `s`-generic that forces the name
for `N`'s code to be a valid code for a `μ_s`-null set. By ccc, the
countably many possible ranks of this name below that condition are
bounded by a single countable ordinal `β ∈ L`. Read the name by a Borel
map `y ↦ c(y)` in `L`, using the empty code off the condition and on the
`ν`-null exceptions (which `s` avoids). So `N = B_{c(s)}`, where `B_c` is
the Borel set coded by `c`, every `c(y)` has rank `≤ β`, and
`μ_y(B_{c(y)}) = 0` for `ν`-almost every `y`. Evaluation of codes of
rank `≤ β` is Borel by recursion on the rank, so
`N° = {(y, t) : t ∈ B_{c(y)}}` is a Borel set coded in `L` whose sections
are `μ_y`-null `ν`-a.e. Disintegrating, and using that `μ_y` is
concentrated on `f⁻¹(y)`, its pullback `N* = {t : (f(t), t) ∈ N°}` has
`μ(N*) = ∫ μ_y(B_{c(y)}) dν = 0`. `N*` is itself a `μ`-null Borel set
with a code in `L`; use that code directly. Membership for this
bounded-rank Borel evaluation is absolute, so `r ∉ N*` (randomness of
`r`) gives `r ∉ B_{c(s)} = N`. *(Codex J21 item 8: the evaluation
relation for arbitrary Borel codes is not uniformly Borel, so the
earlier joint-measurability and disintegration step needed this rank
bound.)*

*Step 2: split off the atoms.* In `L[s]`, `μ_s = (atomic part) +
(continuous part ρ)`, and the atoms form a countable set enumerated in
`L[s]`. If `r` is an atom of `μ_s`, then `r ∈ L[s]`. Otherwise `ρ ≠ 0` and
`r` avoids every `ρ`-null Borel set coded in `L[s]`: **remove** the
(countable) atom set from it, so that what remains is `μ_s`-null and `r`
avoids it by Step 1; `r` is outside the removed atom set anyway.
*(Codex J21 item 8: the earlier wording added the atoms to the null set,
and that union can have positive `μ_s` measure.)* Normalise `ρ`. By the measure-isomorphism
theorem **[classical]**, there is a Borel `g ∈ L[s]` carrying `ρ` to the
fair-coin measure on a `ρ`-conull Borel domain; `r` lies in that
domain by the same reasoning (its complement is `ρ`-null). Then `g(r)` is
fair-coin random over `L[s]`. ∎

So PR #67 Prop 4 is complete: in `L[r]`, a `Δ¹₂(s)` ultrafilter exists
iff `L[s] = L[r]`. Local Conjecture 11 holds in `L[r]` for every
parameter. The "quotient of measure algebras is a measure algebra" fact
is not needed in its general form. Disintegration is the separable case
of it.

**Verdict on the splitting test. [proved where stated, otherwise open]**

| question | answer |
|---|---|
| Does a splitter with a flip symmetry kill `Δ¹₂(a)` ultrafilters? | **yes** (Thm A); covers Cohen, random, Silver, Mathias (Cor 2) |
| Does every splitter have one? | **open**; the piece method cannot replace it (Prop 6) |
| Is the `𝔲 < 𝔰` model a counterexample? | **no**: it has no splitter over any `L[a]` (Prop 4) |
| Where must a counterexample live? | a model of the form `L[a][x]` with no surviving inner-model ultrafilter, no Cohen, random, dominating or flip-symmetric reals over `L[a]` (Prop 5) |
| A concrete counterexample target | survival of `U₀` modulo the density-zero ideal while adding a `Z`-small hitting real (Thm 7) |
| Conjecture 11 | **untouched**: the splitting test is equivalent to its splitting part (Prop 5.3) |

**Relation to Schilhan's Question 7.1.** The exact question reads "Is it
consistent that `𝔲_B < 𝔲`? Is it consistent that there is a `Π¹₁`
ultrafilter base while `ℵ₁ < 𝔲`?" **[source, read 2026-11-30]**. Neither
`𝔯` nor `𝔰` appears in Schilhan's §7 **[source]**. A model with a
`Δ¹₂(a)` ultrafilter and `𝔯 = ℵ₂` (so `𝔲 = ℵ₂` too) would refute the
splitting test (PR #70 Prop 4) and answer the second half of Q7.1
positively. The twisted construction of Theorem 7, run along an
`ω₂`-iteration, is the shape such a model would have. The converse
direction (a positive splitting test gives `𝔯 = ℵ₁`) is PR #70 Prop 4.

*[Correction 2026-12-01: Question 7.1 is answered in print, Schilhan,
J. Symb. Logic 87 (2022) Thm 1.3, and the one-real case is on his 2020
seminar slides p. 20; see [NAMEABLE-ULTRAFILTERS-SYNTHESIS.md](NAMEABLE-ULTRAFILTERS-SYNTHESIS.md) (PR #138).]*

## 4. Status

| item | status |
|---|---|
| Lemma 1: reduction to `L[a][x]`, `U₀ ∈ L[a]`, single analytic piece (for the side `y ∈ U`) | proved; (c) corrected per Codex J21 item 1 |
| `L[a][x]` is a set-generic extension of `L[a]` (old Vopěnka sentence) | **deleted** (Codex J21); now an explicit hypothesis where forcing over `L[a]` is used |
| Thm A: flip symmetry kills (in `M[G]` for any definition, in `V` for `Δ¹₂(a)`) | proved; mechanism = Schilhan Thms 6.1–6.3 (source) |
| Cor 2: Cohen, random, Silver, Mathias have flip symmetries | proved |
| Prop 3: flip-symmetric names are splitters | proved |
| Prop 4: `𝔲 < 𝔰`, Sacks, Miller models have no splitter over any `L[a]` | proved (models at PR #70's level: source statements) |
| Prop 5: shape of a counterexample; splitting test ⇔ splitting part of local Conj 11 | proved |
| Prop 6: piece method fails (`I_split`-positive Borel filters, splitting-tree body in a filter) | proved |
| Thm 7: twisted survival gives `Δ¹₂(a, c)` UFs for `Σ¹₂(a)`-definable `U₀`; necessary `I`-small hitting real | proved with the added hypotheses (Codex J21 item 7); unqualified version **false** |
| Prop 8: PR #67 Prop 4(c) unconditional | proved from classical disintegration and isomorphism theorems; rank bound and atom removal added (Codex J21 item 8) |
| Splitting test for rigid splitters | **open** |
| Does Shelah's splitting forcing over `L` leave a `Δ¹₂` ultrafilter? | **open**, not attempted |
| `U₀` survives modulo `Z` while a `Z`-small hitting real is added? | **open**, the counterexample target |

## Sources

- D. Schilhan, *Coanalytic ultrafilter bases*, arXiv 1912.09138: Cor 6.4,
  Thms 6.1–6.3 (weak homogeneity plus flips, parity map for Silver),
  Thm 7.1, Question 7.1. Full PDF read for these statements on 2026-11-30.
  Question 7.1 is answered in Schilhan, JSL 87 (2022) Thm 1.3 (see the
  correction in §3).
- Rokhlin disintegration and the measure-isomorphism theorem: standard
  (e.g. Kechris, *Classical Descriptive Set Theory*, 17.E and 17.41)
  **[classical, recalled; section numbers not rechecked]**.
