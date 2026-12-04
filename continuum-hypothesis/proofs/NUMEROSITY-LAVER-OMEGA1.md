# Numerosity in the `ω₁` Laver model: a reduction, a rigidity theorem, and the Mathias contrast

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](README.md).

Status checklist: NUMEROSITY-LAVER-OMEGA1-CHECKLIST.md.
Follows `NUMEROSITY-AND-CH.md` §5a–§5b (PRs #56, #61) and reuses
`REALS-THAT-ESCAPE-NAMING.md` §8 (PR #57). Written 2026-11-29, three passes.

Tags as in the earlier notes: **[paper]** argued here, self-checked only;
**[source]** statement read in the named source on 2026-11-29;
**[classical]** standard, recalled and not re-read; **[open]**.

## 0. In plain language

The question was whether the `ω₁`-length Laver model `W₁` (CH holds there)
has a nameable numerosity, which comes down to a boldface `Δ¹₂`
nonprincipal ultrafilter. Conjecture 11 predicts **no**. The `ω₂` proof
(Thm 18) counts cardinals and cannot work at `ω₁`.

What this note settles:

1. **The question is really about one Laver real (Thm A).** If `W₁` has a
   `Δ¹₂(r)` ultrafilter, then one Laver real `ℓ` over some `L[g]` already
   carries a `Δ¹₂(g)` ultrafilter in `L[g][ℓ]`. So a Laver row for
   Schilhan's Cor 6.4 ("a Cohen, random or Silver real over `L[r]` kills
   every `Δ¹₂(r)` ultrafilter") would settle `W₁`. It would also give a
   second proof for `W₂`.
2. **Schilhan's method transplants (Prop B).** That method finds two generic
   reals that build the same model, pass through the same deciding
   condition, and attach complementary sets. Any such pair for Laver
   forcing proves the Laver row.
3. **It fails for the obvious set (Thm C).** Below a *rigid* Laver condition,
   every value a generic branch takes beats everything seen before. So two
   generic branches can only line up their interval boundaries by an exact
   coincidence of values, and rigidity rules that out. The splitting set of
   Prop 16, and every set built the same way, is neither almost disjoint
   from nor almost covering its partner. This is a real obstruction, not a
   missing trick: rigid conditions are dense, so the deciding condition can
   always be taken rigid.
4. **Mathias forcing passes, and the reason is exact (Thm E).** A Mathias
   real also dominates, but deleting one element of a Mathias real leaves a
   Mathias real through the same condition. That flips the parity of every
   later interval. So a Mathias real over `L[r]` kills every `Δ¹₂(r)`
   ultrafilter, and the `ω₁` Mathias model (CH, `𝔟 = ℵ₁`) has no nameable
   numerosity. **Conjecture 11 passes the Mathias `ω₁` test.**

What stays open is one lemma about Laver forcing alone (§4, Lemma LC): does
`L[g][ℓ]` contain two `L[g]`-generic Laver reals through a given condition
whose sets are complementary, by *any* map, not only tree isomorphisms?
Thm C shows the tree-isomorphism route is closed for every pointer-built
set. Section 4 says what a proof or a counterexample would have to do.

## 1. Pass 1: reduction to one Laver step

`W₁ = L[G]`, `G` generic for the countable-support iteration `P_{ω₁}` of
Laver forcing over `L`. `ℓ_β` is the Laver real added at stage `β`.
Laver trees here are trees `T ⊆ ω^{<ω}` with a stem, where every node
above the stem has infinitely many successors. This is the usual variant,
and its generic real dominates.

**Facts used [classical].** (i) For `β < ω₁`, `L[G_β] = L[g_β]` for a real
`g_β` coding `⟨ℓ_γ : γ < β⟩`. (ii) `ℓ_β` is `L^{L[g_β]}`-generic over
`L[g_β]`. (iii) Every real of `W₁` is in some `L[g_β]` (properness,
`cf ω₁ > ω`; Prop 6.1 of `REALS-THAT-ESCAPE-NAMING.md`).

**Theorem A (reduction). [paper]** Suppose `W₁` has a `Δ¹₂(r)` nonprincipal
ultrafilter `U`. Then for some `β < ω₁`, with `g = g_β` and `ℓ = ℓ_β`,
there is a `Δ¹₂(g)` nonprincipal ultrafilter in `L[g][ℓ]`. In fact the same
`Σ¹₂` formula `φ(X, r)` defines one there.

*Proof.* Take `β` with `r ∈ L[g_β]`. Then `Σ¹₂(r)` is a special case of
`Σ¹₂(g_β)`. "`φ(·, r)` defines a nonprincipal ultrafilter" is a
conjunction of `Π¹₃` clauses: `∀X (φ(X) ∨ φ(ω∖X))`, closure under
intersection, upward closure, and no finite set. Each is downward absolute
from `W₁` to the inner model `L[g_β][ℓ_β] = L[G_{β+1}]`, by Shoenfield on
the `Σ¹₂` and `Π¹₂` matrices. This is the computation of §5a. ∎

So the `ω₁` question reduces to the **one-step Laver question**:

> **(Q_Lav)** Can `L[g][ℓ]`, with `ℓ` Laver over `L[g]`, have a
> `Δ¹₂(g)` nonprincipal ultrafilter?

"No" for every `g` gives no `Δ¹₂` ultrafilter in `W₁`, and also in `W₂` (same
reduction), in any Laver iteration of length `ω₁` or `ω₂`, and in every
model with a Laver real over each `L[r]`. The converse (a "yes" in one
step gives one in `W₁`) does not follow. A one-step ultrafilter would also
have to extend coherently through ℵ₁ more stages.

For comparison, `L[g][ℓ]` has a `Δ¹₂(g ⊕ ℓ)` ultrafilter, since
`ℝ ⊆ L[g ⊕ ℓ]` and `ω₁` is preserved. The whole question is whether the
parameter `ℓ` can be dropped.

**Proposition B (Schilhan's method, Laver form). [paper]** Let `M = L[g]`
and let `Ẋ ∈ M` be a Laver name for a subset of `ω`. Suppose that for
densely many `p` there are Laver trees `r, r' ≤ p` in `M` and a tree
isomorphism `σ : r → r'` in `M` (length-preserving, order-preserving,
bijective) such that

```
r ⊩ Ẋ[σ(ℓ̇)] =* ω ∖ Ẋ[ℓ̇].                                   (★)
```

Then (Q_Lav) has answer no for this `g`.

*Proof.* Suppose `φ(·, g)` defines an ultrafilter in `M[ℓ]`. Let `D'` be
the set of `r` such that some `p ≥ r` decides `φ(Ẋ)` and admits
`(r, r', σ)` as in (★). `D'` is dense: given `q`, extend it to a decider
`q₁` (deciders are dense open), then to `q₂ ≤ q₁` in the dense set of the
hypothesis, and take its `r ≤ q₂`. So the generic meets `D'` in some `r`,
with its `p ≥ r` also in the generic, and `ℓ` passes through `r`. Then `σ(ℓ)` is `M`-generic through
`r' ≤ p`: `σ` maps the dense sets of `L↾r` in `M` onto dense sets of
`L↾r'`. Also `M[σ(ℓ)] = M[ℓ]`, since `σ ∈ M` is invertible. Say
`p ⊩ φ(Ẋ)`. Then `M[ℓ] ⊨ φ(Ẋ[ℓ])`, and also
`M[ℓ] = M[σℓ] ⊨ φ(Ẋ[σℓ])`. By (★) the two sets are complementary mod
finite, and both lie in a nonprincipal ultrafilter. That is impossible.
The case `p ⊩ ¬φ(Ẋ)` is symmetric, using complements. ∎

This is exactly the shape of Schilhan's Thms 6.1–6.3 **[source:
arXiv 1912.09138, read 2026-11-29]**. For Cohen, `c ↦ c'` flips the bits
beyond the stem. For Silver, it flips the first undetermined bit. In both
cases the map is an automorphism of the forcing that fixes the deciding
condition and complements the set. Weak homogeneity of the tail is not
needed here, because Thm A has already moved the question into `M[ℓ]`.

A **two-sided weakening** also suffices. Use one isomorphism `σ₁` giving
`Ẋ[ℓ] ∩ Ẋ[σ₁ℓ] =* ∅` for the case `p ⊩ φ(Ẋ)`, and another `σ₂` giving
`Ẋ[ℓ] ∪ Ẋ[σ₂ℓ] =* ω` for the case `p ⊩ ¬φ(Ẋ)`. Thm C rules out both.

## 2. Pass 2: Laver rigidity

**Definition.** A Laver tree `p` is **rigid** if any two distinct nodes of
`p` above the stem have disjoint successor sets.

**Lemma 1 (rigid conditions are dense and open). [paper]** Every Laver tree
has a rigid subtree, and every subtree of a rigid tree is rigid.

*Proof.* Enumerate the nodes above the stem as `u₀, u₁, …`. At step `n`,
for each `j ≤ n`, put into `S_j` one element of `succ(u_j)` not used in any
`S_i` so far. Each `S_j` is infinite and the `S_j` are pairwise disjoint.
Keep only the nodes reachable through the chosen successors. The second
claim is immediate. The same diagonal choice, picking each new element
with an `h`-value not used before, makes the successor sets' `h`-images
pairwise disjoint for any finite-to-one `h` (used in Thm C). ∎

**Lemma 2 (birth order). [paper]** Let `r, r'` be Laver trees in `M`, both
`≤` a rigid `p`, with a tree isomorphism `σ : r → r'` in `M`. Let `x` be
`M`-generic through `r` and `y = σ(x)`. Then:

1. For every `F : ω^{<ω} × ω^{<ω} → ω` in `M`, for all large `k`,
   `x(k) > F(x↾k, y↾k)` and `y(k) > F(x↾k, y↾k)`.
2. If `x ≠ y`, then for all large `k, k'`, `x(k) ≠ y(k')`.

*Proof.* 1. Note `y↾k = σ(x↾k)` because `σ` is length-preserving. Given
`q ≤ r`, prune each node `u` of `q` above its stem. Drop the finitely many
successors `v` with `v ≤ F(u, σu)`, or whose `σ`-image `σ(u⌢v)` ends in a
value `≤ F(u, σu)`. Only finitely many go, because `σ` is a bijection on
successors and only finitely many values lie below a bound. The result is
a Laver tree `≤ q` that forces the inequality from its stem on.
2. Once `x` and `y` differ, `x↾k ≠ y↾k` for all later `k`. If `k = k'`,
then `x(k) ∈ succ_p(x↾k)` and `y(k) ∈ succ_p(y↾k)` are disjoint by
rigidity. If `k < k'`, item 1 with `F ≥` every entry gives `y(k') > x(k)`,
and symmetrically for `k > k'`. ∎

In words: below a rigid condition, a generic pair behaves like the worst
case. Each new value exceeds everything either branch has produced so far,
and the two branches never repeat each other's values. The only freedom
left is the order of the two new values within one level, and that order
is set by `σ`.

**Pointer recipes.** For `h ∈ M`, `h : ω → ω` finite-to-one with
`h(v) > v`, put `a⁰ = 0` and `aⁿ⁺¹ = h(x(aⁿ))`, and

```
X_h(x) = ⋃_n [a^{2n}, a^{2n+1}).
```

`h(v) = v + 1` is the splitting set `X_d` of Prop 16. `h(v) =` "right end
of the ground block containing `v`" is the block variant. The boundary
`aⁿ⁺¹` is a number produced at time (coordinate) `aⁿ`, and it is also the
next time at which the recipe reads `x`. That double role is what Prop 16
uses to dominate `M`, and it is what Thm C exploits.

**Theorem C (no complementing isomorphism for pointer recipes). [paper]**
Let `h` be as above and `p` **`h`-rigid** (distinct nodes above the stem
have successor sets with disjoint `h`-images; this implies rigid, and such
conditions are dense by Lemma 1). Let `r, r' ≤ p`, `σ : r → r'` a tree isomorphism,
all in `M`. For `x` generic through `r` and `y = σ(x)`, both
`X_h(x) ∩ X_h(y)` and `(ω∖X_h(x)) ∩ (ω∖X_h(y))` are infinite. So neither
(★) nor its two-sided weakening holds below any `h`-rigid condition. These
are dense, so the method of Prop B cannot use any pointer recipe.

*Proof.* If `x = y` it is trivial, since `X_h(x)` is infinite and
co-infinite. Otherwise, let `(aⁿ)` be the boundaries of `x` and `(bᵐ)`
those of `y`. Lemma 2 (which holds since `p` is rigid) gives, eventually:

- (no coincidence) `aⁿ ≠ bᵐ`. A coincidence `h(x(a)) = h(y(b))` with
  `a = b` contradicts the disjoint `h`-images. With `a ≠ b` it
  contradicts Lemma 2.1, where `F` bounds the finitely many `v` with
  `h(v) ≤ max h(entries)`.
- (late births land late) If `aⁿ < bᵐ⁻¹`, then `bᵐ = h(y(bᵐ⁻¹)) > h(x(aⁿ))
  = aⁿ⁺¹`, because `y(bᵐ⁻¹)` beats `F(x↾bᵐ⁻¹, …)` and `x(aⁿ)` is an entry
  of `x↾bᵐ⁻¹`. Symmetrically with `x` and `y` swapped.

Take an `x`-interval `[aⁿ, aⁿ⁺¹)` far out, and let `bᵐ⁻¹` be the first
`y`-boundary `≥ aⁿ`. By no-coincidence, `bᵐ⁻¹ > aⁿ`. By late-births,
`bᵐ > aⁿ⁺¹`. So each `x`-interval contains **at most one** `y`-boundary,
and by symmetry each `y`-interval contains at most one `x`-boundary.
An `x`-interval with no `y`-boundary would sit inside a `y`-interval that
then contains both its ends `aⁿ, aⁿ⁺¹` (no coincidence), which is two
boundaries. So the boundaries strictly alternate eventually:
`aⁿ < bᵐ < aⁿ⁺¹ < bᵐ⁺¹ < …`. Each `x`-interval `[aⁿ, aⁿ⁺¹)` then meets two
consecutive `y`-intervals in the nonempty pieces `[aⁿ, bᵐ)` and
`[bᵐ, aⁿ⁺¹)`. One of these two `y`-intervals is even and one is odd. So
every even `x`-interval meets an even `y`-interval, and every odd one meets
an odd one, eventually. ∎

**Why this is the Laver-specific obstruction. [paper]** Complementing two
interval sets means their boundary sets agree mod finite with a parity
shift. Making them almost disjoint means each even interval of one sits
inside an odd interval of the other. Either way a `y`-boundary has to land
in a window that the `x`-recipe opened *at the same time*. With pointer
recipes, the window opens at the moment the previous boundary is read.
Below a rigid condition, a value born later beats everything before it,
and two values born at the same time are distinct. So alignment would
need an exact coincidence of values, once per period, and rigidity forbids
it. Cohen and Silver conditions cannot impose rigidity: a bit is a bit.
Laver conditions can, because a Laver tree may thin every successor set
freely. This is the same feature that made local codings fail in
`REALS-THAT-ESCAPE-NAMING.md` §8f, now seen from the ultrafilter side.

**Remark (other recipes) [sketch].** By Lemma 2, any Borel recipe whose
interval boundaries are derived from values by finite-to-one maps in `M`
runs on "birth order" below a rigid condition. The proof of Thm C uses
only two facts: (a) boundaries born later land later, and (b) the time at
which a branch's next boundary is born lies above its current boundary.
Fact (b) is what any recipe that splits ground sets à la Prop 16 seems to
need. I have not turned this into a theorem about all Borel recipes. Note
that recipes reading the values at a fixed ground set of times fail for a
parity reason instead. Both branches then have boundaries born at the
same times, and an even interval of one cannot fit inside an odd interval
of the other.

## 3. Pass 3: the Mathias contrast

**Theorem E (Mathias reals kill nameable ultrafilters). [paper, classical
ingredient]** If there is a Mathias real over `L[r]`, there is no
`Δ¹₂(r)` nonprincipal ultrafilter.

*Proof.* Let `m` be Mathias over `M = L[r]`, enumerated `m₀ < m₁ < …`, and
let `X(m) = ⋃_n [m_{2n}, m_{2n+1})`. Suppose `φ(·, r)` defines a
nonprincipal ultrafilter `U` in `V`. As in Thm A, it defines one in `M[m]`
(by downward absoluteness of the `Π¹₃` clauses). Some Mathias condition
`(s, A)` in the generic decides `φ(Ẋ)`. Let `m' = m ∖ {m_{|s|}}`. Then:

- `m'` is Mathias-generic over `M` **[classical: Mathias 1977, every infinite
  subset of a Mathias real is Mathias generic]**;
- `m'` passes through `(s, A)`, since `s ⊑ m'` and `m' ∖ s ⊆ m ∖ s ⊆ A`;
- `M[m'] = M[m]`, since the two differ by one element;
- `m'_i = m_{i+1}` for `i ≥ |s|`, so `X(m') =* ⋃_n [m_{2n+1}, m_{2n+2}) =*
  ω ∖ X(m)`.

So `φ(X(m))` and `φ(X(m'))` have the same truth value in the one model
`M[m]`, yet the two sets are complementary mod finite. That contradicts
`U` being a nonprincipal ultrafilter. ∎

**Corollary F. [paper]** The countable-support Mathias iterations of
length `ω₁` and `ω₂` over `L` have no boldface `Δ¹₂` nonprincipal
ultrafilter, and so no `Δ¹₂` numerosity. The `ω₁` one satisfies CH and
`𝔟 = ℵ₁`. Mathias reals dominate, so by Prop 16 no inner-model ultrafilter
generates there either. **Conjecture 11 passes the `ω₁` Mathias test.**

*Proof.* As in Thm A, every `r` lies in some `L[g_β]`, and the stage-`β`
Mathias real is Mathias over `L[g_β] ⊇ L[r]`. Apply Thm E with parameter
`g_β`. ∎

So among the standard dominating-real forcings, nameable ultrafilters die
under Hechler (it adds Cohen reals, so Schilhan Cor 6.4 applies) and
under Mathias (Thm E). Laver is the one that resists. In the language of
Thm C, the Mathias real is *not* rigid. Deleting one element is a
generic-preserving move that shifts every later boundary by exactly one
place. Laver trees can forbid every move of that kind that is a tree
isomorphism.

**Does `W₁` contain Mathias reals?** If it had one over every `L[r]`, Thm E
would settle `W₁` at once. I recall that the Laver model has `𝔥 = ℵ₁`,
which would rule out Mathias reals added cofinally **[recalled,
unchecked; Blass's Handbook table]**. So that shortcut is very likely
closed.

## 4. Where the `ω₁` Laver test stands

| item | status |
|---|---|
| Thm A: `W₁` question reduces to one Laver step over some `L[g]` | proved |
| Prop B: a complementing tree isomorphism (or the two-sided version) answers it "no" | proved |
| Lemmas 1–2: rigid conditions are dense; generic pairs follow birth order | proved |
| Thm C: no pointer recipe (Prop 16's `X_d` and its block variants) admits one | proved |
| Thm E, Cor F: Mathias reals kill `Δ¹₂(r)` ultrafilters; the `ω₁` and `ω₂` Mathias models have none | proved (Mathias 1977 used as a classical fact) |
| `W₁` itself | **open** |

> **Update (2026-11-29, `LAVER-COMPLEMENTATION.md`).** (Q_Lav) is answered
> **no** without LC: a Laver real over `L[a]` kills every `Δ¹₂(a)`
> ultrafilter (Thm 2 there), so `W₁` has no `Δ¹₂` ultrafilter. LC is no
> longer needed and stays open as a side question.

**The decisive lemma.** Everything now rests on one statement about a
single Laver real.

> **Lemma LC (Laver complementation) [open].** For every real `g`, with
> `M = L[g]` and `ℓ` Laver over `M`: there are a name `Ẋ ∈ M` and, densely
> below every condition `p`, an `M`-generic Laver real `ℓ'` through `p`,
> such that `ℓ' ∈ M[ℓ]`, `M[ℓ'] = M[ℓ]` and `Ẋ[ℓ'] =* ω ∖ Ẋ[ℓ]`.

LC implies (Q_Lav) "no", hence no `Δ¹₂` ultrafilter in `W₁` or `W₂`, by the
proof of Prop B. Here `ℓ'` need not be a tree-isomorphic image of `ℓ`.
Thm C closes only the tree-isomorphism route with pointer recipes. Two
ways forward remain:

1. **Delayed maps.** Let `ℓ'(k)` depend on `ℓ↾f(k)` for some `f(k) > k + 1`.
   Thm C's alignment failed because `y` had to commit to a boundary
   before `x` revealed the window. A delayed map lets `y` wait. The cost
   is that genericity of `ℓ'` is no longer automatic. A delayed image of a
   Laver tree need not contain the body of a Laver tree. The concrete
   first test is the map that implements Mathias's deletion on the
   boundary sequence: `y` copies `x`, except that it merges the first two
   intervals beyond the stem. Is `y` `M`-generic through `p`, for `p`
   rigid?
2. **A positive construction.** If every candidate `ℓ'` fails for the same
   reason as Thm C, then rigidity is a structure theorem, and it suggests
   how to *define* `U` in `M[ℓ]`. Decide each set by its birth-order
   pattern below a rigid condition, which is invariant under all the
   regenerations Thm C allows. That would be a counterexample to
   Conjecture 11, a nameable numerosity with no surviving inner-model
   ultrafilter. Its coherence across `ℵ₁` stages is a separate step.

The `REALS-THAT-ESCAPE-NAMING.md` §8 items (`σ_unb` at limits, `W₁ ≡_{Σ¹₃}
W₂`) are not needed for either route. Thm A puts the whole question at a
successor stage, where Groszek's Thm 7 holds (every new real of `M[ℓ]`
constructs `ℓ` over `M`). So by minimality, every `ℓ'` in LC
automatically satisfies `M[ℓ'] = M[ℓ]` as soon as `ℓ' ∉ M`.

## 5. Sources

- Schilhan, *Coanalytic ultrafilter bases*, arXiv 1912.09138: Thm 1.4,
  Thms 6.1–6.3, Cor 6.4–6.5, Def 7.1 and Thm 7.1, Question 7.1 **[source,
  read 2026-11-29 via machine-extracted PDF text]**. The paper names no
  Laver, Miller, Mathias or Sacks results, and asks nothing about them.
- Horvath–Özalp, *Laver ultrafilters*, arXiv 2602.01478, and Horvath's
  Winter School 2026 slides **[source, partly read]**. These are about
  `L_U` having the Laver property. Their intro states that there are no
  Laver ultrafilters in the Laver, Mathias or Miller models, because those
  models have no rapid ultrafilters. Nothing there on definable
  ultrafilters. Not used in the proofs.
- Mathias 1977 (*Happy families*): infinite subsets of Mathias reals are
  Mathias **[classical]**.
- Groszek 1987 Thm 7 (via Switzer), Brendle–Löwe 1999 Thm 4.1: as in
  `REALS-THAT-ESCAPE-NAMING.md` §8.

Novelty: I did not find Thm C or Thm E stated. Thm E is a two-line
variation on Schilhan's Thm 6.1 and is probably folklore. Treat novelty as
unclaimed.
