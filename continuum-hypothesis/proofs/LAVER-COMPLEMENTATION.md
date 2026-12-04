# One Laver real kills every nameable ultrafilter

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](README.md).

Status checklist: LAVER-COMPLEMENTATION-CHECKLIST.md.
Follows `NUMEROSITY-LAVER-OMEGA1.md` (PR #63), which reduced the `ω₁`
Laver question to one Laver step and left it resting on Lemma LC. Also
corrects a remark in `NUMEROSITY-AND-CH.md` §5a. Written 2026-11-29, three
passes. Script: `numerosity/laver_interleave_check.py`.

Tags as in the earlier notes: **[paper]** argued here, self-checked only;
**[source]** statement read in the named source on 2026-11-29;
**[classical]** standard, recalled and not re-read; **[scripted]**;
**[open]**.

## 0. In plain language

PR #63 asked whether the `ω₁`-length Laver model `W₁` has a nameable
numerosity, which is the same as a boldface `Δ¹₂` nonprincipal ultrafilter.
It got the question down to one Laver real `ℓ` over a model `L[g]`, and
then tried to answer it by finding two generic reals with complementary
sets (Lemma LC). Laver rigidity blocked every natural attempt.

This note answers the question **without LC**, and the answer is **no**.

1. **A coding of ultrafilters that no Laver tree can measure (Lemma 1).**
   Turn a branch `x` into a set `F(x)` made of every other interval
   between the numbers `n + max(x(0), …, x(n))`. In any Laver tree you are
   free to pick each next value as large as you like, so you can pick two
   branches whose intervals interleave however you want. Pick them so
   that the two sets are almost disjoint, or so that together they cover
   almost everything. An ultrafilter can't contain both sets of the first
   pair or miss both sets of the second. So no Laver tree's branches lie
   wholly inside `F⁻¹(U)` or wholly outside it.
2. **One Laver real is enough (Thm 2).** If a real is Laver-generic over
   `L[a]`, then there is no `Δ¹₂(a)` nonprincipal ultrafilter. The proof
   pulls the ultrafilter back into `L[a]`, finds a Laver tree in `L[a]`
   whose branches all land on one side of `F⁻¹(U)`, and then applies
   Lemma 1 there.
3. **So the `ω₁` Laver model has no nameable numerosity (Cor 3).** CH holds
   there. **Conjecture 11 passes the `ω₁` Laver test.** By the same token,
   PR #63's one-step question (Q_Lav) has answer no for every `g`.
4. **The mechanism is the same one behind every known kill (Thm 5).**
   Schilhan's Cohen and Silver proofs and PR #63's Mathias proof (Thm E)
   are all instances. Sacks and Miller forcing must fail it, since they
   keep P-points alive. That gives a ZFC fact about perfect and Miller
   trees for free (Cor 7).

Why PR #63 missed this: it insisted that the two branches be generic,
because it worked inside the one model `L[g][ℓ]`. Generic branches obey
"birth order" (Lemma 2 there), and that order is exactly the interleaving
that never separates the sets. Thm 2 needs the two branches only in the
*ground* model `L[a]`, where they can be picked freely.

What stays open: whether a real that merely **dominates** `L[a]`, without
being Laver-generic, already kills `Δ¹₂(a)` ultrafilters. (Answered yes
in `DOMINATING-REAL-KILLS-ULTRAFILTERS.md`, Thm 3, which also removes
Cor 4's dependence on Spinas 1994.) The boldface
version is true (Cor 4, via Brendle–Löwe). Lemma LC itself is no longer
needed and is left open (§4).

## 1. Pass 1: a coding no Laver tree can measure

Laver trees are as in PR #63: trees `T ⊆ ω^{<ω}` with a stem, where every
node above the stem has infinitely many successors. `[T]` is the set of
branches.

**The coding.** For `x ∈ ω^ω` put

```
b_n(x) = n + max(x(0), …, x(n)),        F(x) = ⋃_j [b_{2j}(x), b_{2j+1}(x)).
```

`b_n(x)` is strictly increasing in `n`, so `F(x)` is an infinite,
co-infinite union of intervals. `F` is continuous (recursive): whether
`m ∈ F(x)` is settled by `x↾(m+1)`, since `b_n(x) ≥ n`.

**Lemma 1 (interleaving). [paper, scripted]** Every Laver tree `T` has
branches `x, y` with `F(x) ∩ F(y)` finite, and branches `x', y'` with
`F(x') ∪ F(y')` cofinite. Hence, for every nonprincipal ultrafilter `U`
on `ω`, the set `A_U = F⁻¹(U) = {x : F(x) ∈ U}` satisfies: no Laver tree
`S` has `[S] ⊆ A_U`, and no Laver tree `S` has `[S] ∩ A_U = ∅`.

*Proof.* Let `s` be the stem, `k = |s|`. We build two branches through
`s`, one coordinate at a time, in an order of our choosing. Each time,
pick the next value from the (infinite) successor set of the current node
and make it larger than every `b`-value chosen so far, in either branch.
Then the new `b`-value is larger than all earlier ones. So the merged
order of the two boundary sequences `a_n = b_n(x)`, `c_n = b_n(y)` (for `n
≥ k`) is exactly the order in which we chose the coordinates. If `k` is
odd, first choose `x(k)` and then `y(k)`, so we may assume the pattern
starts at an even index `K`.

*Almost disjoint.* Choose coordinates in blocks `x(2j), x(2j+1), y(2j),
y(2j+1)` for `2j ≥ K`. Then

```
a_{2j} < a_{2j+1} < c_{2j} < c_{2j+1} < a_{2j+2} < …
```

Each even `x`-interval `[a_{2j}, a_{2j+1})` sits inside the odd
`y`-interval `[c_{2j−1}, c_{2j})`, so `F(x) ∩ F(y) ⊆ [0, a_K)`.

*Almost covering.* Choose `x(K), y(K)`, then blocks `x(2j+1), x(2j+2),
y(2j+1), y(2j+2)` for `2j ≥ K`. Then

```
a_K < c_K < a_{K+1} < a_{K+2} < c_{K+1} < c_{K+2} < a_{K+3} < a_{K+4} < …
```

Now `[a_{2j}, a_{2j+1}) ∪ [c_{2j}, c_{2j+1}) = [a_{2j}, c_{2j+1})`, because
`c_{2j} < a_{2j+1}`. The next even `x`-interval starts at `a_{2j+2} <
c_{2j+1}`, so the union runs on without a gap. Hence `F(x') ∪ F(y') ⊇
[a_K, ∞)`.

*The consequence.* If `[S] ⊆ A_U`, take the almost disjoint pair in `S`.
Both sets lie in `U`, but their intersection is finite. If `[S] ∩ A_U =
∅`, take the almost covering pair. Both complements lie in `U`, but the
complements meet in a finite set. Either way `U` fails to be a
nonprincipal ultrafilter. ∎

The two branches use the successor sets of *different* nodes and never
need to share a value. So rigid trees (distinct nodes have disjoint
successor sets, PR #63 Lemma 1) are no obstacle.
`numerosity/laver_interleave_check.py` builds both pairs in 320 trees,
rigid ones included, and checks the interval arithmetic exactly. It also
runs the control that PR #63's Thm C predicts must fail: choosing
coordinates in birth order `x(n), y(n), x(n+1), …` gives pairs that
overlap in every even interval.

**Correction to `NUMEROSITY-AND-CH.md` §5a. [paper]** That note says an
ultrafilter is Laver-measurable, so "the Judah–Shelah and Brendle–Löwe
characterisations say nothing about ultrafilters" in the Laver model. The
argument given there is right for the coding `x ↦ ran x`. But a
regularity property applies to every `Δ¹₂` set of reals, and `A_U` is a
`Δ¹₂(a)` set whenever `U` is a `Δ¹₂(a)` ultrafilter. (`U` is `Σ¹₂(a)`, and
`X ∉ U ⇔ ω ∖ X ∈ U` is `Σ¹₂(a)` too; `F` is recursive.) By Lemma 1, `A_U`
is never Laver-measurable. So Laver regularity **does** settle the Laver
case. That is Cor 4 below.

## 2. Pass 2: one Laver real

**Classical facts used.**

- (Sh) Shoenfield absoluteness: `Σ¹₂(a)` statements are absolute between
  `V` and any inner model containing `a`. Hence `Π¹₃(a)` statements go
  down from `V` to such inner models. For a `Σ¹₂(a)` formula `ψ`, the
  Shoenfield tree `T_ψ ∈ L[a]` on `ω × κ` (for an uncountable `κ` of the
  model) satisfies `p[T_ψ] = {y : ψ(y)}` there, and in every model every
  branch of `T_ψ` projects into `{y : ψ(y)}`.
- (P) Laver forcing is proper, so it preserves `ω₁`. If `x` is
  Laver-generic over `M` with generic filter `G`, then `x ∈ [r]` for every
  `r ∈ G`.
- (M) ZFC proves every analytic set is Laver-measurable: for every
  analytic `B` and Laver tree `q` there is `r ≤ q` with `[r] ⊆ B` or
  `[r] ∩ B = ∅`. *Sketch:* take a countable `N ≺ H_θ` containing `B`'s
  code and `q`, pick `r₀ ≤ q` in `N` deciding `ℓ̇ ∈ B`, and by fusion take
  `r ≤ r₀` all of whose branches are `N`-generic. By `Σ¹₁` absoluteness
  between the collapse of `N[y]` and `V`, every branch `y` lands on the
  decided side.

**Theorem 2 (a Laver real over `L[a]` kills `Δ¹₂(a)` ultrafilters).
[paper, classical ingredients]** Suppose some real `x` is Laver-generic
over `M = L[a]`. Then there is no `Δ¹₂(a)` (equivalently `Σ¹₂(a)`)
nonprincipal ultrafilter on `ω`.

*Proof.* Suppose `φ(X, a)` is `Σ¹₂` and defines a nonprincipal ultrafilter
`U`.

1. *The ultrafilter goes down to `M`.* "`φ` defines a nonprincipal
   ultrafilter" is a conjunction of `Π¹₃(a)` clauses (PR #63, Thm A). By
   (Sh) they hold in `M`. Call the ultrafilter there `U^M`.
2. *The generic real picks a side.* In `V`, either `F(x) ∈ U` or
   `ω ∖ F(x) ∈ U`. Let `ψ(y)` be `φ(F(y))` in the first case and
   `φ(ω ∖ F(y))` in the second. `ψ` is `Σ¹₂(a)`, so by (Sh) `M[x] ⊨ ψ(x)`.
3. *A countable piece.* Let `T ∈ M` be the Shoenfield tree of `ψ` on
   `ω × ω₁^M`. By (P), `ω₁^{M[x]} = ω₁^M`, so `x ∈ p[T]` in `M[x]`, with a
   witness whose ordinals lie below some `α < ω₁^M`. So `x ∈ B_α :=
   p[T↾α]`. Since `α` is countable in `M`, `B_α` is an analytic set with a
   code in `M`, and `B_α ⊆ {y : ψ(y)}` in every model.
4. *A whole Laver tree on that side, in `M`.* By the forcing theorem some
   `q ∈ G` forces `ℓ̇ ∈ B_α`. Work in `M`. By (M) the conditions `r` with
   `[r] ⊆ B_α` or `[r] ∩ B_α = ∅` are dense. If none below `q` were of the
   first kind, then some `r ∈ G` would have `[r] ∩ B_α = ∅`. But `x ∈ [r]`
   by (P), and `x ∈ B_α`, while disjointness is `Π¹₁` and holds in `M[x]`.
   So there is `r ≤ q` in `M` with `M ⊨ [r] ⊆ B_α ⊆ {y : ψ(y)}`.
5. *Lemma 1 inside `M`.* Apply Lemma 1 in `M` to `r` and `U^M`. In the
   first case `M ⊨ [r] ⊆ A_{U^M}`, which Lemma 1 forbids. In the second
   case `M ⊨ [r] ∩ A_{U^M} = ∅`, which it also forbids. ∎

Only step 2 uses the ultrafilter in `V`. Everything else happens in
`L[a]`. Note that the argument cannot be run inside `L[a]` alone, as it
must not be, since `L` has a `Δ¹₂` ultrafilter. In `L[a]`'s own Laver
extension, nothing forces `φ(F(ℓ̇)) ∨ φ(ω ∖ F(ℓ̇))`. Step 2 needs the
outer model where `φ` is still an ultrafilter.

**Corollary 3 (the `ω₁` Laver model). [paper]** Let `W₁ = L[G]` be the
countable-support Laver iteration of length `ω₁` over `L`. Then `W₁ ⊨ CH`
and `W₁` has no boldface `Δ¹₂` nonprincipal ultrafilter, so no `Δ¹₂`
numerosity. Since `W₁` has dominating reals over every `L[b]`, no
inner-model ultrafilter generates there either (Prop 16 of
`NUMEROSITY-AND-CH.md`). **Conjecture 11 passes the `ω₁` Laver test.**

*Proof.* CH: an `ω₁`-length countable-support iteration of proper forcings
of size `ℵ₁` over `L` **[classical]**. Let `U` be `Δ¹₂(r)`. As in PR #63
§1, `r ∈ L[G_β] = L[g_β]` for some `β < ω₁`. Put `a = g_β ⊕ r`. Then
`L[a] = L[G_β]`, and the stage-`β` Laver real `ℓ_β` is Laver-generic over
it. Apply Thm 2 in `W₁`. ∎

So PR #63's Thm A is not even needed for `W₁`. The one-step question is
also settled.

**Corollary 3′ (Q_Lav). [paper]** For every real `g` and `ℓ` Laver over
`L[g]`, `L[g][ℓ]` has no `Δ¹₂(g)` nonprincipal ultrafilter. (Thm 2 with
`a = g`, `V = L[g][ℓ]`.) This is the "Laver row" that PR #63 asked to add
to Schilhan's Cor 6.4.

**Corollary 4 (the dominating form). [paper + source]** If every `L[a]`
has a real dominating `ω^ω ∩ L[a]`, there is no boldface `Δ¹₂`
nonprincipal ultrafilter. Equivalently: a `Δ¹₂(r)` ultrafilter forces some
`L[a]` to have unbounded reals in `V`, i.e. no single real dominates
`ω^ω ∩ L[a]`.

*Proof.* Brendle–Löwe 1999, Thm 4.1: "The following are equivalent: (i)
`∀a ∈ ω^ω : ω^ω ∩ L[a]` is σ-bounded in `ω^ω` (ii) `Δ¹₂(𝕃)` (iii)
`Σ¹₂(𝕃)`", where σ-bounded means some single real dominates it and `𝕃`
is Laver measurability in the sense used here **[source: arXiv
math/9703203, statement and definitions read 2026-11-29; the direction
(i)⇒(ii) is proved there by reference to Spinas 1994, which I have not
read]**. Under (i), `A_U` is a `Δ¹₂` set, so it is Laver-measurable,
contradicting Lemma 1. ∎

Cor 4 covers the `ω₂` Laver model too, which gives a second proof of
Thm 18 of `NUMEROSITY-AND-CH.md` with no cardinal counting. It also covers
the Hechler and Mathias models, already known to have no `Δ¹₂`
ultrafilter for other reasons.

**Where this leaves Conjecture 11. [paper]** Cor 4 is exactly the
"dominating" shadow of the conjecture's "only if" direction. If an
`L[b]`-ultrafilter generates, no real dominates `L[b]` (Prop 16). Cor 4
proves that conclusion from a `Δ¹₂` ultrafilter alone: some `L[a]` must
stay undominated. What remains of the conjecture is the gap between "some
`L[a]` stays undominated" and "some `L[b]`-ultrafilter survives".

## 3. Pass 3: one mechanism

The proof of Thm 2 used three facts about Laver forcing: it preserves
`ω₁`, analytic sets are measurable for it, and Lemma 1. Call a continuous
`F : X → P(ω)` **splitting** for a tree forcing `P` (conditions `p` with
bodies `[p] ⊆ X`) if every `[p]` contains a pair with almost disjoint
`F`-images and a pair whose `F`-images almost cover `ω`.

**Theorem 5 (general form). [paper]** Let `P` be a tree forcing whose
generic real lies in the body of every condition in the generic, that
preserves `ω₁`, and for which ZFC proves every analytic set measurable in
the sense of (M). If some recursive `F` is splitting for `P`, then a
`P`-generic real over `L[a]` kills every `Δ¹₂(a)` nonprincipal
ultrafilter. (If `F` is only continuous with code `c`, use `L[a ⊕ c]`.)

*Proof.* Thm 2's proof, word for word, with `P` for Laver forcing. ∎

Instances.

| forcing | splitting `F` | pair in each body | result |
|---|---|---|---|
| Laver | Lemma 1's `F` | free interleaving, Lemma 1 | Thm 2 (new) |
| Mathias `(s, A)` | intervals between consecutive elements of `m` | `m` and `m` minus its first element beyond `s`: complementary | PR #63 Thm E again |
| Silver (partial functions with co-infinite domain) | intervals between consecutive 1s of `x` | flip the first free bit (keeping infinitely many 1s): complementary | Schilhan's Silver case (Thms 6.1–6.3) |
| Cohen | `x` itself, as a subset of `ω` | flip every bit beyond the stem: complementary | Schilhan's Cohen case, in an "up to meagre" variant of (M) |

In the Mathias and Silver rows, one pair is complementary mod finite, so
it serves as both the disjoint and the covering pair. Cohen forcing needs
the version of (M) that holds modulo meagre sets. The bit flip is a
homeomorphism that preserves comeagreness, so the same proof goes
through; this is Schilhan's argument. Random forcing is the measure
analogue, and I have not checked whether a single splitting `F` exists
for positive closed sets (follow-up 3).

**Sanity check: Sacks and Miller must fail. [paper, classical
ingredients]** Sacks and Miller forcing preserve P-points
**[classical]**, are proper, and measure analytic sets. In `L[c]` there
is a `Δ¹₂(c)` P-point (CH and a `Δ¹₂(c)` well-order). After a Sacks or
Miller real over `L[c]` it generates an ultrafilter, which is `Σ¹₂(c)` (`X
∈ U' ⇔ ∃Y ∈ L[c] (Y ∈ U ∧ Y ⊆* X)`). So Thm 5 would give a
contradiction if some `F` coded by `c` were splitting. Hence:

**Corollary 7. [paper]** No continuous `F : 2^ω → P(ω)` is splitting for
Sacks forcing, and no continuous `F : ω^ω → P(ω)` is splitting for
Miller forcing. For every such `F` there is a perfect (respectively
superperfect) tree whose body has no `F`-almost-disjoint pair or no
`F`-almost-covering pair.

*Proof.* "`F` is splitting for `P`" says: every condition has a pair with
an arithmetical property. That is `Π¹₂(c)`, so it is absolute between `V`
and `L[c]`, and then between `L[c]` and `L[c][s]`. Apply the paragraph
above. ∎

I have not found a direct combinatorial proof of Cor 7. The reason it must
hold is visible, though. A Sacks or Miller tree is allowed to delay its
splits, and between splits the branch values are forced. A fixed `F`
reads the values at fixed places. The tree can then put its splits where
`F` can't use them to interleave. A Laver tree can't delay: every node
above the stem splits infinitely, so free interleaving is always
available. That is the whole difference between Laver and Miller here.

## 4. What happens to Lemma LC

**LC is no longer needed.** It was a means to (Q_Lav), and Cor 3′
answers (Q_Lav) directly. The one-generic method (PR #63, Prop B) was
looking for two generic reals inside `L[g][ℓ]` with complementary sets.
Thm 2 instead uses one generic real to place a whole Laver tree of
*ground* reals on one side of the ultrafilter, and then picks the two
reals by hand in the ground model.

**Proposition 6 (the merge map leaves rigid conditions). [paper]** This
answers PR #63's first suggested attack. Let `h` be finite-to-one with
`h(v) > v`, `X_h` the pointer recipe of PR #63 (boundaries `a⁰ = 0`,
`aⁿ⁺¹ = h(x(aⁿ))`), and `p` an `h`-rigid condition (distinct nodes above
the stem have successor sets with disjoint `h`-images). Let `x ∈ [p]` and
`m ≥ 1` with `a^{m−1}` past the stem. Then no `y ∈ [p]` agrees with `x`
below `a^{m−1}` and has boundary sequence `a⁰, …, a^{m−1}, a^{m+1},
a^{m+2}, …` ("merge the two intervals after `a^{m−1}`").

*Proof.* `y`'s boundary after `a^{m−1}` is `h(y(a^{m−1}))`. Here
`y(a^{m−1}) ∈ succ_p(x↾a^{m−1})`, while `a^{m+1} = h(x(a^m))` with `x(a^m)
∈ succ_p(x↾a^m)`. These are distinct nodes, since `a^m > a^{m−1}`, so the
`h`-images of their successor sets are disjoint. So `h(y(a^{m−1})) ≠
a^{m+1}`. ∎

So the Mathias-style deletion has no Laver analogue for pointer recipes,
even before genericity is asked for. With Lemma 1's `F` the question
changes shape: boundaries are born at every coordinate, so a merge would
need `y` to skip a coordinate, which no branch of a tree can do. Whether
LC holds for *some* name `Ẋ` and some generic-preserving map is left
**[open]**. It now matters only as a structural question about Laver
forcing: are there two `L[g]`-generic Laver reals with `L[g][ℓ] =
L[g][ℓ']` and complementary sets?

## 5. Status

| item | status |
|---|---|
| Lemma 1: `F⁻¹(U)` is never Laver-measurable, for any nonprincipal `U` | proved, scripted |
| correction: §5a of `NUMEROSITY-AND-CH.md` ("regularity can't settle it") | corrected |
| Thm 2: a Laver real over `L[a]` kills every `Δ¹₂(a)` ultrafilter | proved (classical ingredients) |
| Cor 3: `W₁` (CH) has no nameable numerosity; Conj 11 passes the `ω₁` Laver test | proved |
| Cor 3′: (Q_Lav) has answer no for every `g` | proved |
| Cor 4: dominating reals over every `L[a]` ⇒ no `Δ¹₂` ultrafilter | proved from Brendle–Löwe Thm 4.1 (statement read) |
| Thm 5 and its table: Laver, Mathias, Silver, Cohen are one mechanism | proved (Cohen and Silver rows are Schilhan's) |
| Cor 7: no `F` is splitting for Sacks or Miller | proved via forcing; no direct proof |
| Prop 6: the merge map leaves `h`-rigid conditions | proved |
| Lemma LC itself | open, no longer needed |
| one dominating real over `L[a]` (not Laver-generic) suffices? | yes: `DOMINATING-REAL-KILLS-ULTRAFILTERS.md` Thm 3 (follow-up PR) |

## 6. Sources

- Brendle–Löwe, *Solovay-type characterizations for forcing-algebras*,
  JSL 64 (1999), arXiv math/9703203: Thm 4.1 statement, §2 definitions of
  `𝕃`-measurable and σ-bounded **[source, read 2026-11-29 through a fetch
  of the arXiv PDF]**. The proof of (i)⇒(ii) is by reference to Spinas
  1994 and Brendle–Hjorth–Spinas 1995, not read. Their (ii)⇒(i) proof
  builds Laver branches in alternating pieces of a scale, which is the
  same freedom Lemma 1 uses.
- Schilhan, *Coanalytic ultrafilter bases*, arXiv 1912.09138, Thms
  6.1–6.3, Cor 6.4: as read for PR #63.
- Shoenfield absoluteness, properness of Laver, Sacks and Miller forcing,
  `Σ¹₁` measurability for these forcings, P-point preservation by Sacks
  and Miller forcing: **[classical]**.

Novelty: I did not find Lemma 1, Thm 2 or Cor 7 stated. Lemma 1 is
elementary and Thm 2 follows the pattern of Schilhan's Cor 6.4, so either
may be folklore. Treat novelty as unclaimed.
