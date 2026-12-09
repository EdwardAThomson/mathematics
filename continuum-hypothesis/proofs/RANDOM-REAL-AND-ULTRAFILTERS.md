# One random real and nameable ultrafilters

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](README.md).

Written 2026-11-30. Follow-up 1 of `DOMINATING-REAL-KILLS-ULTRAFILTERS.md`
(PR #66). Checklist: `RANDOM-REAL-AND-ULTRAFILTERS-CHECKLIST.md`. Background:
`NUMEROSITY-AND-CH.md` §2.3–2.4 (Conjecture 11), §5b (sources).

## Plain-language summary

A "nameable numerosity" is a way of comparing sizes of sets of whole numbers
that can be written down by a short formula (a `Δ¹₂` ultrafilter). In `L`,
Gödel's universe, one exists. The question here: add **one** random real `r`
to `L`, i.e. one infinite sequence of fair coin flips that dodges every
measure-zero set `L` can describe. In the new universe `L[r]`:

- **With `r` itself allowed in the formula: yes.** `L[r]` is just as orderly
  as `L` once you are allowed to mention `r`, so the old construction works.
- **Without mentioning `r` (no parameter, or only parameters from `L`): no.**
  Any formula that picks, for each set, "in" or "out" would have to decide
  the coin-flip set `r` against its complement. Flipping finitely many coins
  can't change the verdict, so by the 0–1 law the verdict is "in" with
  probability 0 or 1. But complementing every coin swaps the verdict, which
  forces probability ½. Contradiction (Theorem 2). In formula-complexity
  terms (Theorem 1) the same holds in any bigger universe too.
- **No ultrafilter of `L` survives.** The random set splits every infinite
  set that `L` has, so no old ultrafilter can decide it (Proposition 3).

So the random real behaves like the Cohen real: it kills the nameable
numerosity for exactly the parameters it is random over. Conjecture 11
(a nameable numerosity exists only when an old ultrafilter survives) passes
this test. The test also shows that the two necessary conditions found in
PR #66 (the old reals are unbounded; no Cohen real over them) are not
enough: `L[r]` meets both over `L` and still has no `Δ¹₂` ultrafilter with
parameters in `L` (Corollary 5).

The main kill, Theorem 1, was already known: it is Schilhan's Cor 6.4. The
stronger "any definition" form inside `L[a][r]` (Theorem 2) is also already
implied by Schilhan, *Coanalytic ultrafilter bases*, Theorem 6.2 (an
OD(M) splitting result for free families, allowing a further ground-named
forcing; its trivial-further-forcing case gives Theorem 2; Codex J18 item
3). What this note adds is short self-contained proofs of both (the 0–1
law proof of Theorem 2 is a separate proof, not a new theorem), the
parameter census in `L[r]`, and what it says about Conjecture 11.

Tags as in the checklist: **proved** (self-checked only), **source**,
**classical**, **recalled**, **open**.

## 0. Set-up

`μ` is the fair-coin measure on `2^ω`; a real `x ∈ 2^ω` is read as the set
`{n : x(n) = 1}`. `M` is an inner model of the form `L[a]`, `a` a real. A
real `r` is **random over `M`** if it lies in no null Borel set coded in `M`.
Random forcing is ccc, `ω^ω`-bounding, and adds no Cohen reals
**[classical]**.

For `k ∈ ω`, `h_k` flips every bit at positions `≥ k`; for a finite `F ⊆ ω`,
`f_F` flips the bits in `F`; `σ = h_0` flips all bits (complementation). All
are recursive measure-preserving involutions of `2^ω`. If `x` is random over
`M`, so are `h_k(x)`, `f_F(x)`, `σ(x)`, and they generate the same model:
`M[f_F(x)] = M[x]`, etc.

Key fact about `h_k`: for every `y`, the sets `y` and `h_k(y)` are
complementary above `k`, so `y ∩ h_k(y) ⊆ k` and `ω ∖ (y ∪ h_k(y)) ⊆ k`.

**Lemma 0 (0–1 law for flip-invariant sets). [proved]** If `C ⊆ 2^ω` is
measurable and `μ(C Δ f_F⁻¹C) = 0` for every finite `F`, then `μ(C) ∈ {0, 1}`.

*Proof.* Let `t, t'` have length `n`, and `F = {i < n : t(i) ≠ t'(i)}`. Then
`f_F` maps `[t]` onto `[t']` preserving measure and maps `C` to `C` up to a
null set, so `μ(C ∩ [t]) = μ(C ∩ [t'])`. Summing over the `2^n` strings,
`μ(C ∩ [t]) = μ(C)·μ([t])` for every `t`. So `C` is independent of every
cylinder, hence of the σ-algebra they generate, which contains `C`. So
`μ(C) = μ(C)²`. ∎

## 1. Pass 1: the kill

**Theorem 1 (a random real kills `Σ¹₂(a)` ultrafilters). [proved;
same statement as Schilhan, *Coanalytic ultrafilter bases*, Cor 6.4,
source]** If some real is random over `L[a]`, there is no `Σ¹₂(a)` (in
particular no `Δ¹₂(a)`) nonprincipal ultrafilter on `ω`.

*Proof.* Let `M = L[a]`, `r` random over `M`, and suppose `φ(X, a)` is
`Σ¹₂` and `U = {X : φ(X, a)}` is a nonprincipal ultrafilter. Either `r ∈ U`
or `ω ∖ r ∈ U`; let `ψ(y)` be `φ(y, a)` or `φ(ω ∖ y, a)` accordingly. So
`ψ` is `Σ¹₂(a)` and `ψ(r)` holds.

*Step 1 (a piece coded in `M`).* Let `T ∈ M` be the Shoenfield tree for
`ψ`. Then `ψ(r)` holds in `M[r]` (Shoenfield absoluteness, `M[r] ⊆ V`).
Random forcing is ccc, so `ω₁^{M[r]} = ω₁^M`, and in `M[r]` the witness
for `r ∈ p[T]` is a countable sequence of ordinals below `ω₁^M`, hence
bounded by some `α < ω₁^M`. So `r ∈ B := p[T↾α]`, an analytic set coded
in `M`, and `B ⊆ {z : ψ(z)}` in `V` (`T↾α ⊆ T`). This is the same step as
PR #64 Thm 2 and PR #66 Prop 4.

*Step 2 (`B` has positive measure).* In `M`, analytic sets are measurable:
there are Borel `C ⊆ B` and null Borel `N`, both coded in `M`, with
`B ⊆ C ∪ N`. In the codes, `C ⊆ B` is `Π¹₂` (for every real in `C` there
is an analytic witness) and `B ⊆ C ∪ N` is `Π¹₁`; both transfer upward to
`V` by Shoenfield (Codex J18 item 2 corrected an earlier "both `Π¹₁`"). Since `r ∈ B` and `r ∉ N`, `r ∈ C`. If `μ(C) = 0`
then `C` is a null set coded in `M` containing `r`, impossible. So `μ(C) > 0`.

*Step 3 (flip the tail, in `M`).* By Lebesgue density pick `s ∈ 2^{<ω}`
with `μ(C ∩ [s]) > ½ μ([s])`. Let `k = |s|`. Then `h_k` maps `[s]` onto
itself preserving measure, so `μ(C ∩ h_k⁻¹C ∩ [s]) > 0` and `M` has a
member `y`. Both `y` and `h_k(y)` lie in `C ⊆ B`, so `ψ(y)` and
`ψ(h_k(y))` hold in `V`.

If `ψ = φ`: `y, h_k(y) ∈ U` but `y ∩ h_k(y) ⊆ k` is finite. If
`ψ = φ(ω ∖ ·)`: `ω ∖ y, ω ∖ h_k(y) ∈ U` but their intersection
`ω ∖ (y ∪ h_k(y)) ⊆ k` is finite. Either way `U` is not a nonprincipal
filter. ∎

Note the proof works in any `V` containing `r`, not only in `L[a][r]`, and
uses only that `U` is `Σ¹₂(a)`. Since `Δ¹₂` ultrafilters are always `Σ¹₂`,
and `Σ¹₂` ultrafilters are automatically `Δ¹₂` (`X ∉ U ⇔ ω∖X ∈ U`), the two
classes coincide anyway.

**Theorem 2 (no definable ultrafilter at all, inside `L[a][r]`).
[proved; implied by Schilhan 1912.09138 Thm 6.2 (source, via Codex
J18)]** Let `r` be random over `M = L[a]`. Then no nonprincipal
ultrafilter on `ω` is definable in `M[r]` by any first-order formula with
parameters from `M`.

So inside `L[r]` there is no nonprincipal ultrafilter definable from `L`
parameters at any level: not `Δ¹₂`, not projective, not ordinal definable
from parameters in `L`.

*Proof.* Fix a formula `φ(X, p)` with `p ∈ M`. Work with the forcing
theorem for random forcing over `M`: for every sentence `χ` of the forcing
language there is a Borel set `B_χ` coded in `M` such that for every `x`
random over `M`, `M[x] ⊨ χ(x)` iff `x ∈ B_χ` (take a Borel representative
of the Boolean value `[[χ(ṙ)]]`; the generic filter of `x` is
`{[D] : x ∈ D}`). Let

- `C` represent "`φ(·, p)` defines a nonprincipal ultrafilter on `ω`",
- `B` represent "`φ(ṙ, p)`".

*(a) `C` is flip-invariant.* For finite `F` and `x` random over `M`,
`M[f_F(x)] = M[x]` and `p` is unchanged, so `x ∈ C ⇔ f_F(x) ∈ C`. Hence
the Borel set `E = C Δ f_F⁻¹C` (coded in `M`) contains no real random over
`M`. So `μ(E) = 0` in `M`: otherwise `E` is a random condition, and a real
random over `M` inside `E` exists in a generic extension (which proves the
same claim there). By Lemma 0, `μ(C) ∈ {0, 1}`.

*(b) If `μ(C) = 1`, then `B` is flip-invariant and complement-swapping.*
For `x ∈ C` random, `φ(·, p)` defines in `M[x]` a nonprincipal ultrafilter
`U_x`, and `M[f_F(x)] = M[σ(x)] = M[x]`, so the same `U_x`. Finite changes
don't move a set in or out of a nonprincipal ultrafilter, so
`x ∈ B ⇔ f_F(x) ∈ B`. Exactly one of `x, ω∖x` is in `U_x`, so
`x ∈ B ⇔ σ(x) ∉ B`. As in (a) these hold up to null sets. Lemma 0 gives
`μ(B) ∈ {0,1}`, while `σ⁻¹B = 2^ω ∖ B` up to a null set and `σ` preserves
`μ`, so `μ(B) = 1 − μ(B) = ½`. Contradiction.

So `μ(C) = 0`, and `r ∉ C` because `r` is random. That is,
`M[r] ⊭` "`φ(·, p)` defines a nonprincipal ultrafilter". ∎

*How Theorems 1 and 2 relate.* Theorem 1 is about `Σ¹₂` definitions in any
outer universe; Theorem 2 is about arbitrary definitions but only inside
`M[r]` itself. Theorem 1 inside `M[r]` follows from Theorem 2. Theorem 1 in
a bigger `V` reduces to `M[r]` by Shoenfield: if `φ` is `Σ¹₂(a)` and
defines an ultrafilter in `V`, it defines one on `P(ω) ∩ M[r]` in `M[r]`.
So Theorem 2 gives a second proof of Theorem 1. The Cohen case (PR #66
Prop 4) has the same two forms, with category and the topological 0–1 law
in place of measure.

## 2. Pass 2: survival, parameters, Conjecture 11

**Proposition 3 (no inner-model ultrafilter survives). [proved,
elementary]** If `r` is random over a transitive model `M` of ZFC, then for
every infinite `X ∈ M`, both `X ∩ r` and `X ∖ r` are infinite. Hence no
ultrafilter of `M` generates an ultrafilter in any `V ∋ r`.

*Proof.* For infinite `X`, the set `{x : X ∩ x finite}` is a countable union
of sets `{x : X ∖ n ⊆ ω ∖ x}`, each null (infinitely many fair coins all
tails), and it is coded in `M`. Same for `X ∖ x`. If an `M`-ultrafilter
`U₀` generated `W`, then `r ∈ W` or `ω ∖ r ∈ W`, so some `X ∈ U₀` would
satisfy `X ⊆* r` or `X ⊆* ω ∖ r`. ∎

*Literature pointer, answered.* Random forcing does not preserve P-points,
or any ground ultrafilter, as a base: Prop 3 destroys all of them at once.
(Contrast Sacks and Miller forcing, which preserve P-points; PR #64 Cor 7.)
Schilhan's Cor 6.4 lists Cohen, random and Silver reals (read in PR #61,
`NUMEROSITY-AND-CH.md` §5b.1), so Theorem 1 is covered there; his Cor 6.5
is about adding `ω₁` random reals, not one.

**Proposition 4 (which parameters work in `L[r]`). [proved]**
Let `r` be random over `L` and `V = L[r]`. For a real `s ∈ L[r]`:

(a) If `L[s] = L[r]`, there is a `Δ¹₂(s)` nonprincipal ultrafilter, even a
P-point. Reason: `NUMEROSITY-AND-CH.md` Thm 3.2 relativised to `L[s]`,
along its `Σ¹₂(s)`-good well-order of the reals. In particular `s = r`.
**[classical]**

(b) If `L[r]` contains a real random over `L[s]`, there is no `Δ¹₂(s)`
ultrafilter (Theorem 1) and no `L[s]`-ultrafilter generates (Prop 3).
This covers every `s ∈ L` (`r` itself), and `s = ` the even-indexed bits
of `r` (the odd-indexed bits are random over `L[s]`: the coin-flip
measure is a product, and random forcing for a product measure is a
two-step iteration of random forcings **[classical]**; this is the
product-measure iteration, not the Cartesian product of two ground random
posets). More generally: let `A ∈ L` be a set of coordinates with
infinite complement and `s ∈ L[r↾A]`. Then `r↾(ω∖A)` is random over
`L[r↾A]`, hence over `L[s] ⊆ L[r↾A]`. (Codex J18 item 5: the coordinate
set must be in the ground; nothing of this form follows for a read set
chosen in the extension.)

(c) *Full dichotomy.* For every `s ∈ L[r]` either `L[s] = L[r]` or
`L[r]` has a real random over `L[s]`. So (a) and (b) cover all `s`:
`L[r]` has a `Δ¹₂(s)` ultrafilter iff `L[s] = L[r]`. **[proved from
Fremlin vol. 5, 556F–G and 556K (source, via Codex J18 item 5)]**

*Proof of (c).* `L[s]` is the extension of `L` by the closed subalgebra
`A` of the random algebra `𝔅` generated by `s`; `L[r]` is an extension of
`L[s]` by the quotient `𝔅/A` (Fremlin 556F gives the factorisation).
Fremlin 556K(b): in `L[s]`, the quotient is a probability algebra, with
measure given by the conditional expectation onto `A`. It is separable:
for each old `b ∈ 𝔅` pick old finite-cylinder `b_n` with `μ(b △ b_n) <
2^{−2n}`; the set of base points where the conditional mass of `b △ b_n`
exceeds `2^{−n}` has measure `< 2^{−n}`, so by Borel–Cantelli the
`A`-generic sees `b_n → b` in the quotient metric; and every quotient
element has an old representative (556G(a)). So the countably many
cylinders are dense. The generic then picks the atomic or the atomless
part of the quotient. On an atom the rest of the forcing is trivial and
`L[s] = L[r]`. On the atomless part, the normalised separable atomless
probability algebra is the fair-coin algebra (Maharam), so `L[r]`
contains a real random over `L[s]` **[classical, Maharam]**. The
disintegration route in the merged J21 report gives the same dichotomy.

**What this does to Conjecture 11. [proved]** Conjecture 11 (boldface):
a `Δ¹₂` nonprincipal ultrafilter exists iff for some real `b` some
`L[b]`-ultrafilter generates one in `V`. In `L[r]` both sides are true for
the trivial reason `b = r` (`L[r] = V`). So the boldface conjecture
cannot fail in a single random extension.

The **local form** (for a fixed real `a`: a `Δ¹₂(a)` ultrafilter exists
iff some `L[a]`-ultrafilter generates one) is the informative version. In
`L[r]` it holds for every `a` covered by Prop 4: for `L[a] = L[r]` both
sides hold, for `a` in case (b) both fail. By (c), now unconditional,
it holds for all `a ∈ L[r]`. **Conjecture 11 passes the one-random-real test.**

**Corollary 5 (PR #66's conditions are not sufficient). [proved]** PR #66
showed: a `Δ¹₂(a)` ultrafilter forces `ω^ω ∩ L[a]` to be unbounded and
rules out a Cohen real over `L[a]`. In `L[r]` with `a ∈ L`, both hold
(random forcing is `ω^ω`-bounding, so `L`'s reals even dominate; it adds no
Cohen reals **[classical]**), but there is no `Δ¹₂(a)` ultrafilter
(Theorem 1). So the list of necessary conditions now reads: unbounded, no
Cohen real, **no random real** over `L[a]`, and (Schilhan) no Silver real.

## 3. Pass 3: checks

(i) *The parameter `r` must break the proofs, and does.* In Theorem 1 with
`a = r`, there is no real random over `L[r]` inside `L[r]`. In Theorem 2
with `p = r`, the flips change the parameter: `φ(·, f_F(r))` need not
define the same set as `φ(·, r)`, so (a) and (b) fail. Consistent with
Prop 4(a).

(ii) *Sacks reals must not be caught, and aren't.* In the Sacks model the
`L`-P-point generates a `Δ¹₂` ultrafilter (`NUMEROSITY-AND-CH.md` Thm 3.3).
Theorem 1 needs a measure on the generic's conditions with density and a
tail flip; a Sacks real is not random over `L` (Sacks forcing adds no
random reals) and lies in a null set coded in `L`. Theorem 2 needs the
generic to range over a flip-invariant ergodic family; Sacks conditions are
perfect trees with no such symmetry. Nothing in the proofs applies.

(iii) *The ccc step.* Step 1 of Theorem 1 needs `ω₁^{M[r]} = ω₁^M` so that
the Shoenfield witness is bounded below `ω₁^M`. Random forcing is ccc.
If `ω₁^M < ω₁` the step is still fine, since it is computed in `M[r]`.

(iv) *Theorem 2 is not a regularity argument.* In `L[r]` not every `Δ¹₂`
set is measurable (that needs random reals over every `L[x]`;
Judah–Shelah, `NUMEROSITY-AND-CH.md` §5b.1 **[source]**). `L[r]` has a
`Δ¹₂(r)` non-measurable set, namely the ultrafilter of Prop 4(a). The
proofs use measure only on sets coded in `L[a]`, which is why parameters
in `L[a]` are allowed and `r` is not.

(v) *Lemma 0 measure computations happen in `M`.* "`μ(E) = 0`" for `E`
coded in `M` is arithmetic in the code and absolute. The step "if
`μ(E) > 0` there is a random real in `E`" is used in a generic extension
of `V`; the conclusion about `M` is absolute, so this is harmless.

**Remark 6 (a unifying pattern, and the next test). [the implication
proved; the converse open]** Every real known to kill `Δ¹₂(a)`
ultrafilters adds a real that **splits** every infinite set of `L[a]`:

- Cohen and random reals: directly (density of conditions for Cohen;
  Prop 3 for random).
- Silver reals: through the coding map of PR #64 Thm 5 **[recalled from
  that note, not rechecked here]**.
- Dominating reals (Laver, Mathias, Hechler, PR #66 Thm 3): if `d`
  dominates `ω^ω ∩ L[a]`, put `b₀ = 0`, `b_{n+1} = d(b_n) + b_n + 1`, and
  `x = ⋃_n [b_{2n}, b_{2n+1})`. For infinite `X ∈ L[a]`, the function
  `g_X(k) = min(X ∖ (k+1))` is in `L[a]`, so eventually `d(k) ≥ g_X(k)`,
  and `X` meets every interval `[b_n, b_{n+1})` from some point on. So `X`
  meets `x` and `ω ∖ x` infinitely often.

And the local Conjecture 11 implies the converse statement: if some
`L[a]`-ultrafilter generates `W`, no real splits all of `[ω]^ω ∩ L[a]`
(the splitter or its complement is in `W`, so contains an `L[a]`-set
modulo finite). So:

> **Splitting test.** If one real splitting every infinite set of `L[a]`
> kills every `Δ¹₂(a)` ultrafilter, that is evidence for Conjecture 11
> and unifies Theorem 1, PR #66 Thm 3 and Prop 4, and Schilhan's Silver
> case. If some model has a `Δ¹₂(a)` ultrafilter and a splitting real over
> `L[a]`, Conjecture 11 (local form) is false.

This is follow-up 1 for a new thread, not part of this note.

## 4. Status

| item | status |
|---|---|
| Lemma 0 (0–1 law) | proved |
| Thm 1: random real over `L[a]` kills `Σ¹₂(a)` ultrafilters | proved; = Schilhan Cor 6.4 (source) |
| Thm 2: no ultrafilter definable from `L[a]` parameters in `L[a][r]` | proved (separate proof); implied by Schilhan 1912.09138 Thm 6.2 |
| Prop 3: no inner-model ultrafilter survives a random real | proved |
| Prop 4(a),(b): parameter census in `L[r]` | proved (classical ingredients) |
| Prop 4(b): general form | for `s ∈ L[r↾A]`, `A ∈ L` coinfinite (corrected, Codex J18) |
| Prop 4(c): full dichotomy | proved from Fremlin 556F–G, 556K (Codex J18; was conditional) |
| Conjecture 11 in `L[r]` | passes (boldface trivially; local form for all `a`, via Prop 4(c)) |
| Cor 5: unbounded + no Cohen real is not sufficient | proved |
| Remark 6: splitting test | implication proved; test open |
