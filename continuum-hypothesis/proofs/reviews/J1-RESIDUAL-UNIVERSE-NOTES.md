# J1 residual universe: Theorem 41 step 3 when no generic witness is visible

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](../README.md).

Started 2026-12-01. Eighth bounded J1 pass. It takes up Follow-up 3 of
`J1-GENERIC-WITNESS-NOTES.md` (PR #95). Frozen checklist:
`J1-RESIDUAL-UNIVERSE-CHECKLIST.md` (three passes, then this write-up). This
is an originating-agent paper argument. It is not Lean-checked and has not
been independently refereed; a Codex row asks for that.

*Codex review J28 applied 2026-12-01* (report
`reports/J28-j1-residual-universe.md`: 2 HOLDS, 4 FIX, 1 FAILS). **FAILS,
item 2:** Lemma 2 is withdrawn as an equality. Only
`N[t] ⊆ HOD_{u,t} = N[G_t]` survives (`N = HOD_u`, `G_t` the Vopěnka
filter); Codex gives a Jensen-product counterexample to `HOD_{u,t} = N[t]`.
PR 95 Prop 3 and Theorem 5 below use only the inclusion. Item 3:
Proposition 3 is now a sufficient condition plus an exact condition of a
different form, and Corollary 3a is scoped to the parameterized HOD bases.
Item 4: the size bound in Lemma 4 is dropped and the lemma is stated in
the coding form (also J35 Join 9). Item 6: the almost-disjoint coding
consequence of Prop 6 is restricted to the presentation the report covers.
Item 7: Theorem 7 item 6 quantifies over `p ∈ W`, and Remark 8's
"single use" conclusion is replaced by a conditional obstruction. Items 1
and 5 HOLD. Edits are marked "(Codex J28 item n)".

Sources read: `J1-GENERIC-WITNESS-NOTES.md` (all, especially §§4–6);
`J1-INFINITE-PREFIX-NOTES.md` §3 (Theorem G′, Corollary V);
`CH-AS-COMPRESSION.md` §7a (Theorem 8, Corollary 9) and §7o (Theorem 41).
Standard facts used (Vopěnka's theorem, the intermediate-model theorem,
Shoenfield absoluteness) are cited from their usual statements, not re-read.

Notation as in PR #95. `σ` is `Π¹₃` with ZFC + `σ` ⊢ CH. `H` is
`∀x (ℝ ⊄ L[x])`. `r` is the real from Theorem 41's proof (it codes `q`, `f`
and the parameters), `λ < ω₁`. A **generic witness** for `(r, λ, q)` is a
pair `(N, z)`: `N ⊨ ZFC` an inner model of `W` with `r ∈ N`, `z ∈ [q] ∩ W`
lying in a set-generic extension `N[G] ⊆ W`, and `z_β ∉ N[z↾β]` for all
`β < λ`. By PR #95 Lemma 1 (with Theorem G_λ), a generic witness closes
Theorem 41 step 3.

## Plain-language summary

PR #95 left one universe-shape where the proof route might break: a model of
`σ` with no sharps, where some real `s` makes every real definable from `s`,
where the universe is not a forcing extension of any `L[x]`, and where no
"generic witness" can be found. This thread tried to find a witness there,
or to describe the bad universe exactly.

**What came out.**

1. **The suggested search range is all of `L(ℝ)`.** Under (ii), the model
   `HOD_s^{L(ℝ)}` is `L(ℝ)` itself, so "an inner model between `L[r]` and
   `HOD_s^{L(ℝ)}`" means "any inner model of `L(ℝ)` containing `r`". We may
   also assume `W = L(ℝ) = L[A]` for a set `A ⊆ ω₁` (Lemma 1).
2. **The parameterized HOD base fails when definability collapses.** The
   natural candidate `N = HOD_r` works if one can climb `λ` steps up the
   "definable-from" degrees above `r` without hitting the top
   (Proposition 3). This is a sufficient condition only: the exact
   condition for this base has a different form, and the two are not
   shown to be equivalent (Codex J28 item 3). In universes where every real
   is definable outright (`V = HOD`), `HOD_r` is the whole universe for
   every `r`, so this base gives no witness. That says nothing against
   other definable bases: `L` is definable, and in the known Jensen-type
   models, which are forcing extensions of `L`, `L` is the base that works
   (PR #95's Prop 2).
3. **One theorem covers both earlier cases.** A witness exists as soon as
   `W`'s reals are generic over some inner model `N ∋ r` and no single real
   added to `N` captures all of `W`'s reals (Theorem 5). PR #95's Props 2 and
   3 are the two special cases `N = L[x, r]` and `N = HOD_r` (the second uses
   only the inclusion `N[t] ⊆ HOD_{r,t}`).
4. **Normal form.** Every witness can be taken over a model `L[r, p]` with
   `p` a set of ordinals, by coding the forcing and its name into `p`
   (Lemma 4). So the question is about which constructible-from-a-set models
   `W`'s reals are generic over. (The earlier bound `|B| ≤ 2^{ℵ₀}` on a
   countably generated algebra is withdrawn; Codex J28 item 4.)
5. **The model of `σ` forbids Cohen and random reals over every inner model,
   not only over every `L[x]`** (Proposition 6). Ordinary finite-stem
   almost-disjoint coding with the canonical initial-segment family adds a
   Cohen real (Codex J28 item 6), so it cannot be used. Whether this covers
   every presentation of almost-disjoint coding, and so every use of it in
   Jensen coding, was not checked.
6. **The bad universe, if it exists, has this exact shape** (Theorem 7):
   `W = L[A]`, `A ⊆ ω₁`; every real is definable from one real `s`; no real
   has a sharp; no real is Cohen or random over any inner model; every
   forcing ground of `W` that contains `r` comes within one real of all of
   `W`'s reals; and, for the particular `r` and the failing `λ`, no
   strongly new `λ`-sequence of reals sits inside any one set-generic
   extension of any `L[r, p]` with `p ∈ W`.

**Neither outcome was reached.** No witness was found in general, and no bad
universe was built. The question is now sharper: it asks for a coding method
that avoids Cohen reals, or a proof that none exists. Perfect-tree (Sacks-type)
class coding is the candidate. Remark 8 records a heuristic obstruction to
it; the review (Codex J28 item 7) reduces it to a conditional statement,
which gives no new exclusion.

## Pass 1 (items 1–3): reduce the residual

**Lemma 1 (the residual may be taken to be `L[A]`)** [paper]. Suppose
`W ⊨ ZFC + σ + H` and (ii) `ℝ ⊆ HOD_s^{L(ℝ)}` for some real `s`. Put
`W′ = L(ℝ)^W`. Then

(a) `W′ = HOD_s^{W′}`; in particular `W′ ⊨ ZFC`;
(b) `W′ ⊨ σ + H + CH`, and `W′` has the same reals as `W`;
(c) `W′ = L[A]` for some `A ⊆ ω₁`, `A ∈ W′`;
(d) for every real `u`, `HOD_u^{W′} = W′` iff `s ∈ HOD_u^{W′}` iff
    `ℝ ⊆ HOD_u^{W′}`.

*Proof.* (a) Every set in `L(ℝ)` is definable in `L(ℝ)` from a real and
ordinals; that real is `OD_s` by (ii), so the set is `OD_s`. The same holds
for every element of its transitive closure, so `L(ℝ) = HOD_s^{L(ℝ)}`, which
satisfies AC. (b) `σ` and `H` are projective statements (H is `Π¹₄`), and
`W′` has the same reals as `W`. So both transfer, and `W′ ⊨ CH` because
ZFC + `σ` ⊢ CH. (c) By CH and AC in `W′`, fix in `W′` an enumeration of `ℝ`
of length `ω₁` and code it by `A ⊆ ω₁`. Then `ℝ ∈ L[A] ⊆ L(ℝ) ⊆ L[A]`.
(d) If `s ∈ HOD_u` then every `OD_s` set is `OD_u`, so `HOD_u ⊇ HOD_s = W′`.
The other implications are immediate. ∎

So for Theorem 4 of PR #95 one may replace `W` by `W′`: if `W ⊨ (H_OD)` then
Prop 3 already applies in `W`; otherwise `W′` is a model of
ZFC + `σ` + `H` + `V = HOD_s` + `V = L[A]`. **From now on `W = L[A]`,
`A ⊆ ω₁`, `W ⊨ V = HOD_s`.** Call a real `u` **top** if `HOD_u = W`.

**Item 3 answered.** Under (ii), `HOD_s^{L(ℝ)} = L(ℝ)`. So the suggested
range `L[r] ⊆ N ⊆ HOD_s^{L(ℝ)}` places no upper restriction: it is every
inner model of `L(ℝ)` containing `r`. The real question is which of those
is a usable base.

**Lemma 2 (Vopěnka evaluation)** [standard; proof sketched; **corrected
after Codex J28 item 2 (FAILS)**]. Let `M ⊨ ZF` and let `u, t` be reals of
`M`. Let `N = HOD_u^M`, `B` the Vopěnka algebra of `OD_u` subsets of `2^ω`
(in `N` up to an `OD_u` isomorphism) and `G_t = {X ∈ B : t ∈ X}`, which is
`N`-generic. Then `HOD_{u,t}^M = N[G_t]` and `t ∈ N[G_t]`, so

`N[t] ⊆ HOD_{u,t}^M = N[G_t]`.

*Proof sketch.* (⊆) Each element of `N[G_t]` is `τ^{G_t}` for some
`τ ∈ N`, and is therefore `OD_{u,t}`. The same holds hereditarily. (⊇) Let
`X = {ξ : M ⊨ φ(ξ, t, u, α)}` be an `OD_{u,t}` set of ordinals. Then
`b_ξ = {y : M ⊨ φ(ξ, y, u, α)} ∈ B` and `X = {ξ : b_ξ ∈ G_t}`. Code the
`OD_u` Boolean algebra by ordinal descriptions in `N`: the sequence of
*codes* of the `b_ξ`, for `ξ` below a fixed ordinal, is `OD_u` and
hereditarily so, hence in `N`, and `X ∈ N[G_t]`. Two transitive ZFC models
with the same sets of ordinals are equal. The bit tests `t(n) = i` show
`t ∈ N[G_t]`. ∎

**Withdrawn: `N[G_t] = N[t]`** (the original statement was
`HOD_{u,t} = HOD_u[t]`). The bit tests put `t` into `N[G_t]`; they do not
put `G_t` into the least inner model `N[t]` (Codex J28 item 2).
*Counterexample (Codex).* Take Kanovei–Lyubetsky's finite-support countable
product of Jensen forcing over `L`, with distinct coordinate reals `x_n` and
the `OD` set `X = {x_n : n < ω}`. Finite coordinate permutations make the
product weakly homogeneous for ordinal-parameter sentences, so `HOD = L`.
Let `t` code the sequence of all `x_n` except `x_0`. Then `x_0` is
definable from `t` as the unique element of `X` missing from the decoded
range, so `x_0 ∈ HOD_t`. But `x_0` is generic for the first coordinate over
the product extension by the other coordinates, so `x_0 ∉ L[t] = HOD[t]`.
The same example works for `u = 0`.

So PR #95's Prop 3 stands as written: it needed `y_β ∉ HOD_{r ⊕ t}` and
used only `N[t] ⊆ HOD_{r ⊕ t}`. The earlier claim that Lemma 2 makes
Prop 3's condition exact for the base `N = HOD_r` is withdrawn. What
survives is the following (Codex J28 item 3):

**Proposition 3 (the HOD base)** [paper; **corrected after Codex J28
item 3**]. In `W = L[A] ⊨ V = HOD_s`, let `N = HOD_r^W`. Consider

(a) there is a generic witness `(N, z)` for `(r, λ, q)`;
(a′) there is a sequence of reals `⟨y_β : β < λ⟩` with
     `y_β ∉ HOD_r[y↾β]` for every `β < λ`;
(b) **OD-chain_λ(r)**: there is a sequence of reals `⟨y_β : β < λ⟩` with
    `y_β ∉ HOD_{r, y↾β}` for every `β < λ`.

Then (a) ⇔ (a′), and (b) ⇒ (a). The conditions do not depend on `q`.
**No equivalence between (a′) and (b) is claimed**: the earlier
"equivalent" rested on the withdrawn equality of Lemma 2.

*Proof.* Each sequence belongs to an evaluation-generic extension of
`HOD_r` by the surviving Vopěnka assertion (Lemma 2), so only strong
newness matters. Given `y`, build `z` by step 3 of Theorem 41:
`z_β = h_{z↾β}(y_β)`. The fibre homeomorphisms are coded by `r`, so `z↾β`
and `y↾β` are mutually recoverable over `N` and `N[z↾β] = N[y↾β]`; hence
`z_β ∉ N[z↾β]` iff `y_β ∉ N[y↾β]`. This gives (a′) ⇒ (a), and the converse
reads `y_β = h^{-1}(z_β)` off a witness. For (b) ⇒ (a′), use
`N[y↾β] ⊆ HOD_{r, y↾β}` (Lemma 2). ∎

So OD-chain_λ(r) is **sufficient** for a witness over the HOD base, and
its failure is only a **necessary** condition on a residual model (Codex
J28 item 3).

**Corollary 3a.** If `W ⊨ V = HOD`, for example if the sequence of reals
coded by `A` is definable without parameters, then OD-chain_λ(r) fails for
every `r` and every `λ ≥ 1`, and `HOD_r = W` for every `r`, so the
parameterized HOD bases give no witness. **This rules out only the
parameterized HOD bases**; it says nothing against other definable bases
such as `L` (Codex J28 item 3).

*Illustration.* `L[a]` for a Jensen real `a` has `V = HOD`, because `a` is a
`Π¹₂` singleton **[classical]**. It is a forcing extension of `L`, so the
base `L` (with `L[a]` generic over it) does what the HOD bases cannot.
(H fails in `L[a]`; it is shown only to illustrate the mechanism.) `L` is
itself definable in `L[a]`. *Withdrawn (Codex J28 item 3):* the earlier
wording called `L` a non-definable base and said that in Jensen-type
universes all definable bases are useless. Only the parameterized HOD bases
are shown to be useless under `V = HOD`.

## Pass 2 (items 4–6): normal form, one theorem, and what `σ` forbids

**Lemma 4 (normal form, coding form)** [paper; **corrected after Codex
J28 item 4 and J35 Join 9**]. If `(N, z)` is a generic witness for
`(r, λ, q)`, then there is a set of ordinals `p ∈ N` such that `(L[r, p], z)`
is a generic witness.

*Proof (J35 Join 9).* Let `z ∈ N[G]`, `G` `P`-generic over `N`, `ż` a
`P`-name for `z`. Choose in `N` a set of ordinals `p` coding the transitive
closure of `P` and `ż`. Then `P` and `ż` belong to `L[r, p] ⊆ N`. Every
dense subset of `P` in `L[r, p]` is in `N`, so the same filter `G` is
generic over `L[r, p]`, and its valuation of `ż` gives the same sequence
`z`. Since `L[r, p][z↾β] ⊆ N[z↾β] ∌ z_β`, strong newness passes down. ∎

*Withdrawn (Codex J28 item 4).* The original lemma also said that `z` can
be taken generic for a forcing whose Boolean completion is generated by
countably many elements, with `|B| ≤ 2^{ℵ₀}` in `N`. Countable complete
generation gives **no** continuum bound. Codex's countertest: over a ground
with a cardinal `κ > 2^{ℵ₀}`, force a surjection `f : ω → κ` with finite
partial functions. The comparison relation `f(i) < f(j)` is a real, and in
the Boolean completion the comparison bits completely generate the algebra
(by a transfinite recursion of rank tests for `f(i) = α`), which has a
`κ`-sized antichain. The countably generated form can be kept only by
packing into `p` the ordinal-coded algebra, the name bits, the length code
and a set-sized well-founded construction of all Boolean elements from the
generators (J28 item 4 sketches this); it is not needed here, and no
continuum-size bound is available for any other use.

So the residual is precisely: **for no set of ordinals `p ∈ W` is there
`z ∈ [q]` set-generic and strongly new over `L[r, p]`**.

**Theorem 5 (good bases give witnesses)** [paper]. Call an inner model
`N ∋ r` of `W` a **good base** if

(a) every real of `W` lies in a set-generic extension of `N` contained in
    `W`; and
(b) `H_N`: for every real `t ∈ W` there is a real `y ∈ W` with `y ∉ N[t]`.

If `W` has a good base, then it has a generic witness for every `(r, λ, q)`
with `r ∈ N`. Hence Theorem 41 step 3 holds for that `r` (PR #95, Lemma 1).

*Proof.* Run step 3 with `N[z↾β]` in place of `L[r, z↾β]`: at stage `β`, let
`t` code `z↾β` and pick `y_β ∉ N[t]` by (b). Then `z_β ∉ N[z↾β]`, and
`z ∈ N[G] ⊆ W` for some `G`, by (a). ∎

*Special cases.* PR #95 Prop 2 is `N = L[x, r]`, where (a) is the
intermediate-model theorem inside `L[x][G]` and (b) is `H`. PR #95 Prop 3 is
`N = HOD_r^{L(ℝ)}`, where (a) is Vopěnka and (b) is (H_OD), via the
inclusion `N[t] ⊆ HOD_{r,t}` of Lemma 2; the withdrawn equality is not
needed (Codex J28 item 5).

**Corollary 5a (grounds).** If `W = N[G]` for set forcing with `r ∈ N`, and
`N` is not a good base, then there is a real `t` with `ℝ^W ⊆ N[t]`. In
particular `N` is not `L[x]` for a real `x`, by `H`. So in the residual,
**every set-forcing ground of `W` that contains `r` comes within one real of
all of `W`'s reals.** PR #95's condition (iii) is the special case of grounds
of the form `L[x]` (a ground `L[x]` gives the ground `L[x, r]` by the
intermediate-model theorem).

**Proposition 6 (Cor 9 over every inner model)** [paper]. If `W ⊨ σ`, then
no real of `W` is Cohen or random over any inner model `N` of `W`. Hence no
good base `N` has a set-generic extension inside `W` that adds a Cohen or
random real over `N`.

*Proof.* `N ⊇ L`. Every dense open subset of Cohen forcing in `L` is one in
`N`, and every null `G_δ` coded in `L` is coded in `N`. So Cohen or random
over `N` implies the same over `L`, which Corollary 9 (with `r = 0`) forbids. ∎
(Codex J28 item 6: the transfer is immediate, given Corollary 9.)

*Consequence for constructions* [restricted after Codex J28 item 6].
For **ordinary finite-stem almost-disjoint coding** of a set `p ⊆ ω₁` by a
real over `L[p]`, a fixed ground infinite set `E` almost disjoint from all
protected sets gives a Cohen projection: below any condition, lengthen its
stem past the finitely many intersections of `E` with its current
protection sets, then realize any desired further finite binary pattern on
`E`. For the **canonical initial-segment family**, such an `E` exists: take
it from a fixed infinite antichain of tree nodes. (This also works if some
family member is never eligible for protection.) So that forcing adds a
Cohen real over `L[p]`, and a model of `σ` contains no real that comes from
it over any `L[p]` (Codex J28 item 6). **Not established:** the same for
other almost-disjoint presentations or other protected families. Whether
Jensen's coding of the universe ends with a step of exactly the covered
form was not checked, so the earlier sentence "classical Jensen coding
cannot produce the residual universe" is kept only as **[expected]**, for
codings whose real-level step is finite-stem almost-disjoint coding with
the canonical initial-segment family.

## Pass 3 (item 7): the shape of a bad universe

**Theorem 7 (necessary shape)** [paper; collects Lemmas 1–4, Theorem 5,
Prop 6, Cor 9]. Suppose ZFC + `σ` + `H` is consistent, and Theorem 41 step 3
cannot be completed by a generic witness for some `(r, λ, q)` in some model.
Then there is a model `W` with:

1. `W = L[A]`, `A ⊆ ω₁`, `W ⊨ V = HOD_s` for a real `s`, `W ⊨ CH + H`
   (Lemma 1, once Prop 3 has disposed of (H_OD));
2. `ω₁^{L[x]} = ω₁` for every real `x`, so no real has a sharp; no
   `S^{(ω)}`-generic over any `L[x]` (Cor 9);
3. no real is Cohen or random over any inner model (Prop 6);
4. OD-chain_λ(r) fails (Prop 3, sufficient direction: this is a necessary
   condition only); in particular, if `V = HOD`, it fails trivially;
5. every set-forcing ground of `W` containing `r` is within one real of
   `ℝ^W`, and no ground is an `L[x]` (Cor 5a);
6. for every set of ordinals `p ∈ W`, no `z ∈ [q]` is set-generic and
   strongly new over `L[r, p]`, in the exact generic-witness sense of
   Lemma 4 (Codex J28 item 7).

Item 6 is the operative one. Items 1–5 are its visible consequences (items
2–5 with their stated Corollary 9 input and, for item 4, only the
sufficient direction of Prop 3; Codex J28 item 7). By H, `W` does contain
strongly-new `z ∈ [q]` of every countable length. Item 6 says none of them
sits inside a single set-generic extension of any `L[r, p]`. All of this is
at the fixed pair `(r, λ)`: the reductions narrow the residual but give no
generic witness there and no new exclusion at larger countable lengths.

### The candidate construction, and why it may fail

Item 3 forbids almost-disjoint coding. The remaining class-coding technique
that adds no Cohen reals is coding with perfect trees (S. Friedman's
Sacks-type coding; literature not re-read here, so this is flagged
**to check**). A bad universe would then be an `ω₁`-length rigid iteration
`a_α` (`α < ω₁`), with each `a_α` a perfect-tree coding real over
`L[a↾α]`, arranged so that the whole sequence is `OD` (so `V = HOD` and item 4
holds) and `A = ⟨a_α⟩` is not set-generic over any `L[x]` (item 5).

**Remark 8 (the obstruction to that candidate)** [heuristic]. In every
class-coding construction we know, the final real is set-generic over the
inner model `L[p]` generated by the coding apparatus at `ω₁`. That apparatus
is a set `p ⊆ ω₁`, and the final step is a set forcing of size `ℵ₁` over
`L[p]`. *Corrected after Codex J28 item 7.* The earlier text argued that if
a single apparatus `p` carries `ω` (or `λ`) consecutive codings, then
`(L[r, p], ⟨a_{α+n}⟩_n)` is a generic witness, so that item 6 "forces every
apparatus to be used once". That inference is withdrawn: sharing an
apparatus does not by itself give one set-generic extension containing the
whole block, and stagewise coding of new data does not imply strong
newness over `L[r, p]`. What survives is a **conditional obstruction**: a
shared apparatus rules a block out only if it yields joint set-genericity
of the block and strong newness over a base containing `r`, at the relevant
`λ` (an `ω`-block refutes `λ`-flatness only when the failing length is at
most `ω`). Otherwise the single-use and low-apparatus claims are heuristic.
In a single-use iteration, the ground `L[⟨p_α⟩_α]` that carries all
apparatuses at once was proposed as a candidate good base; whether it
satisfies (a) of Theorem 5 was not settled here (PR 103 takes this up).

## Status table

| Item | Status | Where |
|---|---|---|
| 1. Residual may be taken as `W = L[A]`, `A ⊆ ω₁`, `V = HOD_s`, CH, H | **Proved** [paper] | Lemma 1 |
| 2. `HOD_{u,t}` versus `HOD_u[t]`; HOD base | **Equality FAILS** (Codex J28 item 2, Jensen-product counterexample); `N[t] ⊆ HOD_{u,t} = N[G_t]` survives. OD-chain_λ(r) **sufficient** for a witness over `HOD_r`; exact condition is (a′) of Prop 3 | Lemma 2, Prop 3 |
| 3. Is "`L[r] ⊆ N ⊆ HOD_s^{L(ℝ)}`" the right range? | **No upper bound**: it is all inner models of `L(ℝ)` containing `r`; the parameterized HOD bases fail under `V = HOD` (other definable bases such as `L` are not ruled out) | §Pass 1, Cor 3a |
| 4. Normal form of a witness | **Proved** [paper], coding form: base `L[r, p]`, `p ∈ N` a set of ordinals coding the forcing and name; size bound withdrawn (Codex J28 item 4) | Lemma 4 |
| 5. One theorem for Props 2, 3 | **Proved** [paper]: good bases (Codex J28 item 5 HOLDS) | Thm 5, Cor 5a |
| 6. Cor 9 over every inner model | **Proved** [paper]; AD-coding consequence only for finite-stem coding with the canonical initial-segment family (Codex J28 item 6), other presentations not checked | Prop 6 |
| 7. Shape of a bad universe | **Necessary conditions proved** (Thm 7, at the fixed `(r, λ)`); construction **OPEN**; Remark 8 reduced to a conditional obstruction (Codex J28 item 7) | Pass 3 |
| Headline conjecture | **OPEN** | residual = Thm 7 item 6 |

## Dependencies used

- PR #95: Lemma 1, Theorem G_λ, Props 2–3, Theorem 4, §6 (all [paper],
  Codex J26 pending). Every result here that ends in "Theorem 41 step 3
  holds" goes through G_λ.
- PR #90: Corollary V (motivation only; not used in a proof).
- `CH-AS-COMPRESSION.md`: Corollary 9, Theorem 41 ([paper]).
- Standard: Vopěnka's theorem; intermediate-model theorem; Shoenfield.
  Almost-disjoint coding adds Cohen reals: for finite-stem coding with the
  canonical initial-segment family, by the argument in Codex J28 item 6;
  otherwise [expected].
- Independent review: Codex J28 (`reports/J28-j1-residual-universe.md`),
  applied 2026-12-01.

## Follow-ups (not in the frozen checklist)

1. **Decide Remark 8.** Take an `ω₁`-iteration of single-use perfect-tree
   codings and test whether `L[⟨p_α⟩]` is a good base in the sense of
   Theorem 5. If it is, the natural candidate for a bad universe fails. If
   not, extract the counterexample. New thread.
2. Read Friedman's perfect-tree coding (and whether it adds Cohen or random
   reals over the apparatus model) before relying on §Pass 3.
3. Independent check (Codex): done as J28 (2 HOLDS, 4 FIX, 1 FAILS),
   applied 2026-12-01.
