# Naming over the Zermelo universe `V_{ω+ω}`

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](README.md).

Written 2026-11-27. Follow-up to `CONTINUUM-HYPOTHESIS-NOTES.md` §4a, which
asked: if Replacement were dropped, where would Rayo-style naming sit on the
ladder? The natural universe without Replacement is `V_{ω+ω}`, the least
`V_λ` satisfying Zermelo set theory with choice. **[classical]**

Tags as elsewhere: **[Lean]**, **[paper]** argued here and not
independently checked, **[classical]**, **[expected]**, **[open]**.
Everything new here is **[paper]** at sketch level. Nothing is
machine-checked.

## 0. In plain language

`V_{ω+ω}` contains the whole numbers, all sets of them, all sets of those,
and so on for every finite number of power sets, and then stops. Almost all
ordinary mathematics lives in it. Let `Z(n)` be the largest number named by
a formula of set theory with at most `n` symbols, where "for all sets" means
"for all sets in `V_{ω+ω}`".

- **It is a definite rung, strictly between the finite-order rungs and
  Rayo.** `Z` beats naming in third-order, fourth-order, … arithmetic, and
  beats all of those at once. Rayo beats `Z`.
- **My first guess was too low.** I guessed "all finite orders, plus
  one truth step". In fact `Z` absorbs that truth step, and the next, and
  can repeat the step along any well-ordering it can define. The reason is
  that the truth of all finite-order arithmetic is a single set of whole
  numbers, and `V_{ω+ω}` contains every set of whole numbers, so it can use
  that truth set as raw material and start again.
- **What a formula gains over finite-order arithmetic** is the ability to
  say "for some number of power sets" instead of fixing the number in
  advance.
- **The rung has an exact shape (§5a).** It splits into levels 0, 1, 2, …
  by how many times a formula alternates "there is a set" and "for every
  set". Level 0 is one of our existing rungs (the `Π¹₁` rung). Level 1 is
  Busy Beaver with the truth of all finite-order arithmetic as its oracle,
  up to a mild rescaling.
  Level 2 already contains the ladder of repeated truth steps along every
  reasonably simple well-ordering.
  Each level is "Busy Beaver over the oracles that level can describe",
  the same pattern as the second-order rungs. `Z` is the limit of the
  levels.
- **The levels are not jumps of one another**, unlike in arithmetic. A
  first version of this note blamed the missing Replacement axiom for
  that. A test against two other small universes (§5b) shows that is
  wrong. What matters most is whether every object of the universe can be
  named by a number: if so, the levels are jumps (§5b). In `V_{ω+ω}` most
  objects cannot be named. The reverse does not hold in general: §5c has a
  universe with jump levels and no naming. The missing Replacement
  axiom explains something narrower: why the first level is so thin (one
  oracle), and why the ladder of truth steps only appears at level 2.
- **Dropping Replacement does not make the numbers more definite.** Which
  number a formula names over `V_{ω+ω}` already depends on CH, because CH
  is a statement about `V_{ω+2}`. Whether any value of `Z` itself depends
  on it is open (`CH-AND-NAMING.md` §3a).
- **Zermelo set theory cannot prove its own naming function exists.** It
  cannot even prove `V_{ω+ω}` is a set. Proving `Z` well defined needs a
  little Replacement.

## 1. Setting

`L₁` is Rayo's first-order language of set theory and size is symbol count.
`D` is an absolute constant such that `L₁` has a formula of size at most
`D·log₂(n+2) + O(1)` defining the number `n`. `THE-LADDER.md` §3 assumes
such a bound with `D = 6` for a scheme with binary numerals. For pure `∈`
over `V_{ω+ω}`, `D ≤ 343`, and this is now machine-checked as the slope of
Theorem 5 (`ZERMELO-SLOPE-LEAN.md`, 2026-12-01). Lean builds formulas
`numB n j` defining `n` among the von Neumann naturals, of
`343·log₂ n + 34` symbols in the count of `CH-AND-NAMING.md` §1, a bounded
`Nat(x)` guard (327 symbols) that makes `Nat(x) ∧ numB n j` an absolute
definition of `n` over `V_{ω+ω}`, and a `NamingClass` instance for each
level `Σ_n` of §5a. So Theorem 5 holds with `A = 343` for every `n ≥ 2`
and `A = 367` at `n = 1`, where the numeral has to be `Σ₁` and its bounded
doubling formula costs 24 more symbols per digit.
**[Lean: `zermelo_slope`, `zermelo_slope_one`, `sat_absNum_Vωω` in
`rayo-lean-boolos/RayoBoolos/Zermelo*.lean`]** Two conventions matter.
Size is the symbol count plus the size of the variable alphabet (the
largest de Bruijn index), so variables cost as in the paper and the chain,
which reuses one index per digit, stays linear. And a quantifier "bounded
by a number" in §5a is written `Nat(x) ∧ ∀y ∈ x`. No
lower bound on `D` is claimed: 343 comes from one construction. "The Berry step" below means the lemma
`record_lt_at_log_budget` of `rayo-lean/Rayo/NoTop.lean`: if one scheme
can express, by a single formula, "the largest number named by a formula
of size `≤ n` of another scheme", then it beats that scheme at budget
`c + D·log₂(n+2)`. This is the form of Claim B of `THE-LADDER.md` §3 that
does not need the first scheme to extend the second. **[Lean]** For a set `M`, `N₁^M(n)` is the largest number named over `(M, ∈)` by an
`L₁` formula of size `≤ n` (`SECOND-ORDER-RAYO-II.md` §4). Put

```
Z(n) := N₁^{V_{ω+ω}}(n).
```

`A_k(n)` is naming in `k`-th order arithmetic with full semantics. Up to a
linear change of `n` this is `N₁^{V_{ω+k-1}}`, by the proof of Theorem C of
`SECOND-ORDER-RAYO-II.md` with base `V_ω` in place of `V_λ`, together with
the Ackermann coding of `V_ω` in ℕ. **[expected; Theorem C is stated there
for limit `λ > ω`]**

`L_ω` is finite type theory over ℕ: variables of every finite type, each
quantifier of a fixed type, a type-`k` variable costing at least `k`
symbols. `U(n)` is naming in `L_ω`, "all finite orders at once". Clearly
`A_k(n) ≤ U(c_k·n + c_k)`.

`Th_ω ⊆ ℕ` is the set of true `L_ω` sentences.

## 2. Facts about `V_{ω+ω}` used below

1. `ω`, `V_ω` and each `V_{ω+k}` are definable in `V_{ω+ω}`, the last by a
   formula of size `O(k)`. (`V_ω` is the set of sets with finite transitive
   closure; transitive closures and bijections between sets in `V_{ω+k}`
   lie a few levels up. Then take power sets `k` times.) **[paper]**
2. Finite sequences from `V_{ω+k}`, and the satisfaction relation of
   `(V_{ω+k}, ∈)`, are elements of `V_{ω+k+c}` for a fixed `c`. The
   satisfaction relation is the unique set obeying Tarski's clauses.
   **[paper]**
3. Hence `Th_ω` is `Δ₁`-definable over `V_{ω+ω}` (in the hierarchy that
   counts power-set-bounded quantifiers as bounded, §5a): `σ ∈ Th_ω` iff some
   (equivalently every) satisfaction relation for a `V_{ω+k}` large enough
   for `σ` accepts `σ`. **[paper]**

## 3. Lower bounds

**Theorem 1 (`Z` beats all finite orders at once).** There is `c` with

```
Z( c + D·log₂(n+2) ) > U(n)      for every n.
```

In particular `Z` eventually dominates every `A_k`.

*Proof.* By §2, "`φ` is an `L_ω` formula of size `≤ u` naming `m`" is a
single `L₁` formula over `V_{ω+ω}`. Apply the Berry step.
∎ **[paper; the Berry step itself is Lean]**

**Theorem 2 (the truth step can be repeated inside `V_{ω+ω}`).** For
`X ⊆ ℕ` let `E(X)` be the set of true sentences of `L_ω` with an extra
predicate for `X`. So `E(∅) = Th_ω`, and naming in `L_ω + E(∅)` is "all
finite orders plus one truth step". Let `W` be a well-ordering of ℕ that is
definable over `V_{ω+ω}` by a formula of size `d`, and iterate: `T_0 = ∅`,
`T_{β+1} = E(T_β)`, joins at limits, along `W`. Then the whole sequence is
a definable element of `V_{ω+1}`, and

```
Z( c + d + D·log₂(n+2) ) > ( naming in L_ω with a predicate for T_{|W|} )(n).
```

*Proof sketch.* The sequence is coded by one subset of `ℕ × ℕ`. It is the
unique one satisfying the recursion clauses, by induction along `W`. The
successor clause "`S_{b+1} = E(S_b)`" says: for every `k` there is a
satisfaction relation for `(V_{ω+k}, ∈, S_b)` agreeing with `S_{b+1}`,
which is an `L₁` formula over `V_{ω+ω}` by §2. Then the Berry step. ∎ **[paper,
sketch]**

Every computable well-ordering is definable, and so are far longer ones
(any well-ordering of ℕ definable in finite-order arithmetic, for
instance). So the correction to the thread guess is:

> `Z` is not one truth step above "all finite orders". It is above a long
> fine ladder of truth steps, of the same kind as the Rayo+ ladder above
> Rayo (`ABOVE-RAYO.md` §3), built over finite type theory.

*Why the naive upper bound fails.* One might expect the theory of
`V_{ω+ω}` to be arithmetical in `Th_ω`, as arithmetic truth is the
`ω`-jump of the decidable theories of the finite stages `V_n`. (Levels
here are those of §5a.) A `Σ₁`
sentence is indeed true iff it holds in some `V_{ω+k}`, so `Σ₁` truth is
c.e. in `Th_ω`. But at `Σ₂`, `∃x ∀y φ` puts a parameter `x` under an
unbounded quantifier, and elements of `V_{ω+k}` are not nameable by
numbers. The expectation is false, not just unproved: `Th_ω` is a
definable element of `V_{ω+1}`, so its hyperjump is definable too, hence
computable from the theory of `V_{ω+ω}`, and it is not arithmetical in
`Th_ω`. **[paper]**

## 4. Upper bounds

**Theorem 3.** There is `c` with, for every `n`,

```
Z(n) < N₁^{V_{ω+ω+1}}( c + D·log₂(n+2) )   and   Z(n) < Rayo( c + D·log₂(n+2) ).
```

*Proof.* `V_{ω+ω}` is the `⊆`-largest element of `V_{ω+ω+1}`, and is
definable in `V` by a fixed formula. Its truth set is an element in both
cases. The Berry step. ∎ **[paper]** (Corollary C2 of `SECOND-ORDER-RAYO-II.md`
with `κ = ω+ω`.)

By Theorem C of that note, `N₁^{V_{ω+ω+k}}` is `(k+1)`-th order naming over
`V_{ω+ω}`, so the height ladder continues above `Z` exactly as it does
above Rayo.

## 5. Where it sits

```
A_2 < A_3 < … < U < U + truth < … (fine ladder, Thm 2) … < Z < N₁^{V_{ω+ω+1}} < … < Rayo
```

**A reading of the rung [expected].** First-order quantifiers over
`V_{ω+ω}` range over all finite types at once. So `Z` is naming in finite
type theory where the type of a variable may itself be quantified:
"there is a `k` and an object of type `k` such that …". Fixed-type
formulas give `U`. Type quantification is what lets a formula collect the
satisfaction relations of all the `V_{ω+k}` into one object.

That the rung sits just above all finite orders agrees with the known
strength of the theory: Mac Lane set theory is equiconsistent with
finite-order arithmetic (Mathias 2001, as cited by McLarty 2011, §2).
**[classical, via McLarty]**

The internal structure of the rung is worked out in §5a.

## 5a. The exact shape of the rung

Added 2026-11-27, answering the open question of the first version: is `Z`
exactly the limit of iterated truth steps along definable well-orderings?

### The question as posed is vacuous

Every set `R ⊆ ℕ` is computable from a well-ordering `W_R` of ℕ of order
type `ω` (swap `2i` and `2i+1` exactly when `i ∈ R`), and `W_R` is
definable whenever `R` is. The join at stage `ω` of Theorem 2 is indexed
along `W`, and it computes `R`: the element `2i+1` sits at position `2i`
or `2i+1`, and one query tells which, because the sentence `δ_j` defined
by `δ_0 :≡` "the predicate is empty", `δ_{j+1} :≡` "the predicate holds of
`⌜δ_j⌝`" belongs to stage `j+1` and to no other. Hence *every* definable set of numbers is
below some stage of the Theorem 2 ladder, for the trivial reason that the
well-ordering carries it. **[paper]** So "the limit of truth steps along
definable well-orderings" does equal `Z`'s oracle class, but says nothing.
The honest question is how the definable sets are stratified. That has a
clean answer.

### Levels

Work in the hierarchy where quantifiers `∀x ∈ y`, `∃x ∈ y`, `∀x ⊆ y`,
`∃x ⊆ y` are bounded (Takahashi's `Δ₀^P`; Takahashi 1972, definitions as
in Rathjen, *Power Kripke–Platek set theory*, §2). `Σ_0 = Π_0` is the class of
bounded formulas, `Σ_{n+1}` is the class of formulas `∃x ψ` with `ψ ∈ Π_n`,
closed under `∧`, `∨`, `∃`, and quantifiers `∀i < k` bounded by a natural
number; `Π_{n+1}` is the dual. A quantifier `∀y ∈ ω` in front of a `Σ_n`
formula is **not** absorbed, and this is the whole point (see "Why the
levels are not jumps" below). So these are not the liberal classes of
`SECOND-ORDER-RUNGS.md` §1, which are closed under all number quantifiers.
They are also slightly smaller than Takahashi's own `Σ_n^P`, which are
closed under `∀x ∈ a` and `∀x ⊆ a`.
`Δ_n` means both `Σ_n` and `Π_n`. Let `Z_n` be naming by `Σ_n` formulas,
and `Z_0'` naming by formulas `∃x φ` with `φ` bounded in the ordinary
(Lévy) sense, where `x ⊆ y` is not a bound.

**Lemma (the two hierarchies).** For `n ≥ 1`, `Σ_n` here is Lévy's
`Σ_{n+1}` over `V_{ω+ω}`.

This is known over ZFC (Takahashi 1972). McKenzie (2019, Theorem 2.16)
proves `Σ_n^P ⊆ Σ_{n+1}` over a weak base theory that holds in `V_{ω+ω}`,
and proves the other inclusion only over a theory with strong
`Δ₀`-Collection, which fails in `V_{ω+ω}`. So the first half below is in
the literature, and the collapse argument for the second half is the part
that needs a proof here. I have not found it stated for `V_{ω+ω}`. It is a
routine adaptation, not a new result. See `ZERMELO-NAMING-LITERATURE.md`.

*Proof sketch.* `Δ₀^P ⊆ Δ₂` (Lévy) because `v = P(u)` is Lévy-`Π₁`, so the
power sets a bounded formula needs can be quantified up front. Conversely
a Lévy-`Π₁` formula `∀y φ(x, y)` is `Δ₁` here. If it fails, take an
elementary submodel of the transitive closure of `{x, y}` that contains
the transitive closure of `x` and has the same cardinality as it (or is
countable), and collapse. The collapse fixes `x`, does not raise rank, and
is coded by a well-founded extensional relation `E` on a set `A` built from
the transitive closure `t` of `x` by a fixed number of power sets. `A`
must leave room for the new elements of the hull, for example
`A = t ⊔ (t × {0}) ⊔ ω`, and `E` must agree with `∈` on `t` and give
elements of `t` no further predecessors, so that the collapse fixes `x`. Well-foundedness,
"rank below `ω+ω`" (a labelling by pairs coding the ordinals `ω+j`) and
satisfaction of `¬φ` in the coded structure are bounded statements about
that relation. So `∃y ¬φ(x, y)` is equivalent to "there are such `E` and
a labelling", a bounded statement in the parameters `t` and `ω`, which are
themselves `Δ₁`-definable from `x`. Hence it is `Δ₁`. The general case
follows by induction on `n`, using that Lévy's `Σ_{n+1}` over `V_{ω+ω}`
absorbs quantifiers bounded by a number (finite sequences of witnesses
exist). ∎ **[paper, sketch]**

**Proposition 4 (level 0 is the `Π¹₁` rung).** The Lévy-`Σ₁` sets of
numbers over `V_{ω+ω}` are exactly the `Σ¹₁` sets, so `Z_0'` is the
`Σ¹₁`/`Π¹₁` rung of `SECOND-ORDER-RUNGS.md` (Busy Beaver over
hyperarithmetic oracles), up to a linear rescaling.

This is the `V_{ω+ω}` version of the classical facts that `Σ₁` over the
hereditarily countable sets is `Σ¹₂` and `Σ₁` over `L_{ω₁^CK}` is `Π¹₁`
(Spector, Gandy). The bounded rank is the only change. I have not found it
stated, and it should be read as a routine adaptation.

*Proof sketch.* If `∃x φ` holds, take a countable elementary submodel of
the transitive closure of a witness and collapse it. The result is a
countable transitive witness of rank `ω + k` for some finite `k`
(collapsing does not raise rank). It is isomorphic to `(ℕ, E)` for some
relation `E` on ℕ that is extensional and has a rank function into
`ω + k`. Conversely any such `(ℕ, E)` is well-founded, so it collapses to
a transitive set of rank below `ω+ω`, which is in `V_{ω+ω}`. So the
sentence is equivalent to "there are `E`, `k` and a rank function into
`ω + k` with `(ℕ, E) ⊨ ∃x φ`", which is `Σ¹₁`. (A number parameter `m` of
the sentence is located inside `(ℕ, E)` by the arithmetic clause "`a` is
the `m`-th von Neumann numeral".) Note that well-foundedness
is `Π¹₁` in general. It is `Σ¹₁` here only because the rank is bounded by
`ω + k`. In the other direction a `Σ¹₁` sentence `∃X ψ` is Lévy-`Σ₁`, with
`X`, `ω` and the graphs of `+` and `×` as witnesses. Both translations are
linear in size. ∎ **[paper, sketch]**

Over the hereditarily countable sets the same argument gives `Σ¹₂`,
because there a well-founded relation of any countable rank has a
collapse. **[classical]** In `V_{ω+ω}` the ranks stop at `ω+ω`. So one
existential block over `V_{ω+ω}` reaches only the `Π¹₁` rung, and a
formula needs a second block, or equivalently a power set, to get beyond
it.

**Theorem 5 (every level is a Busy Beaver over its own oracles).** For each
`n ≥ 1`, with the notation of `SECOND-ORDER-RUNGS.md` §2,

```
BB_{Σ_n}(ℓ) ≤ Z_n(A·ℓ + C),      Z_n(m) ≤ BB_{Σ_n}(2m + c),
```

for absolute constants `A`, `C`, `c`, where `BB_{Σ_n}` is Busy Beaver over
oracles `Y ⊆ ℕ` that are `Δ_n` over `V_{ω+ω}`, paying for the two
describing formulas. (In second-order arithmetic `A = 6`. Here `A` also
absorbs the cost of writing arithmetic in pure `∈`; see §9.) `Σ_n` and `Π_n` naming
coincide up to an additive constant. And
`Z_{n+1}(c + A·log₂(m+2)) > Z_n(m)`.

*Proof.* `Σ_n` is admissible for naming in the sense of
`SECOND-ORDER-RUNGS.md` §2: it contains the arithmetic `Δ₀` formulas
(relativised to `ω`, at a constant-factor cost in size; the graphs of `+`
and `×` on `ω` are `Δ₁` here, not bounded, which is harmless for `n ≥ 1`), and is closed under `∧`, `∨`, quantifiers bounded by
a number, and `∃y ∈ ω`. Theorem 1 of that note is stated for second-order
arithmetic, but its proof uses only these closure properties: the bounded
quantifiers in its formula `χ` are bounded by numbers. For `Σ`/`Π`
coincidence, if `φ ∈ Σ_n` names `m` then `∀y ∈ ω (y = x ∨ ¬φ(y))` names `m`
and is `Π_n`, since a universal quantifier in front of a `Π_n` formula is
harmless. For strictness, let `S_n` be the set of true `Σ_n` sentences with
number parameters. It is `Σ_n` and its complement is `Π_n`, so `S_n` is
`Δ_{n+1}`, with fixed describing formulas. `Z_n` is computable from `S_n`:
for each formula `φ` of size `≤ m`, "`φ` is true of some number" and "`φ`
is true of two numbers" are `Σ_n` sentences, and if `φ` names a number a
search finds it. So `BB^{S_n}(log₂(m+2) + c) > Z_n(m)`, and the first
inequality of this theorem at level `n+1` gives the claim. ∎ **[paper;
relies on the earlier note's Theorem 1, itself paper]**

**Theorem 6 (level 1 is a single oracle).** A set of numbers is `Δ₁` over
`V_{ω+ω}` iff it is computable from `Th_ω`. (The set-theoretic half is a
routine consequence of the absoluteness of bounded formulas for
transitive sets closed under subsets. The naming half is ours.) Hence

```
Z_1  ≈  BB^{Th_ω}      (up to an n·log n rescaling).
```

*Proof.* Bounded formulas are absolute between `V_{ω+ω}` and each
`V_{ω+j}` containing the parameters, because `V_{ω+j}` contains every
subset of each of its elements. So a `Σ₁` sentence is true iff it is true
in some `V_{ω+j}`, which is a search through `Th_ω`: `Σ₁` sets are c.e. in
`Th_ω`, and `Δ₁` sets computable in it. Conversely `Th_ω` is `Δ₁` (§2).
The rescaling is as in the remark after Theorem 1 of
`SECOND-ORDER-RUNGS.md`. ∎ **[paper]**

So level 1 is the first oracle Busy Beaver above all finite orders. It is
*below* "all finite orders plus one truth step" (`U⁺`), because `U⁺` can
quantify over numbers around the truth predicate and so reaches
`BB^{(Th_ω)′}` and beyond.

**Theorem 7 (level 2 contains the truth-step ladder).** Let `W` be a
well-ordering of ℕ computable from `Th_ω` (for instance any `W` definable
in finite-order arithmetic). Then every stage of the Theorem 2 ladder along `W` is `Δ₂` over
`V_{ω+ω}`, with describing formulas of size
`O(1)` plus the size of a description of `W`.

*Proof sketch.* "`S′ = E(S)`" is `Π₁`: for every `k` and every `v`, `Sat`,
if `v = V_{ω+k}` and `Sat` is the satisfaction relation of `(v, ∈, S)`,
then `Sat` agrees with `S′`. "`w = W`" is `Π₁` because `W` is `Δ₁`. So
"`s` is the ladder along `w`" is `Π₁` (the successor clause is the `Π₁`
condition just described, and the limit clause is a bounded statement
about a join), and "`m ∈ T_β`" is both
`∃s ∃w (Π₁)` and `∀s ∀w (Π₁ → …)`, that is `Σ₂` and `Π₂`. ∎ **[paper,
sketch]**

**Corollary 8.**

```
U  <  Z_1 ≈ BB^{Th_ω}  <  U⁺  <  (Theorem 2 ladder along such W)  <  Z_2  <  Z_3  <  …  <  Z,
```

each `<` meaning "beaten at budget `c + D·log₂(n+2)`", and `Z` is the
limit: a formula of size `n` has fewer than `n` quantifiers, so after
moving them to the front it is `Σ_n`. **[paper]**

### Why the levels are not jumps

In arithmetic, level `n+1` is Busy Beaver with the jump of the level-`n`
oracle. Here `Z_2` is far above `BB^{(Th_ω)′}`. Two separate features of
`V_{ω+ω}` are involved, and the first version of this note ran them
together. §5b tests them against other universes.

**1. Most elements cannot be named by numbers.** At level 2 a formula
`∃x ∀y φ` puts an element `x` under an unbounded quantifier. In arithmetic
`x` is a number, so the inner part is one query to the level-1 truth set
and the whole is one jump. In `V_{ω+ω}` there are uncountably many `x`, no
oracle of numbers can be queried about each, and the quantifier does far
more than a jump. This is what makes the levels tall. It has nothing to do
with Replacement: it is equally true of the universe of second-order
arithmetic, which satisfies Collection (§5b).

**2. Collection fails.** "`S′ = E(S)`" has the form `∀k ∈ ω ∃Sat …`. It is
`Π₁` but not `Σ₁`. (If it were `Σ₁`, then `E(Th_ω)` would be `Δ₁`, so
computable from `Th_ω` by Theorem 6, contradicting Tarski.) To make it
`Σ₁` one would need a single set containing a satisfaction relation for
every `V_{ω+k}`, and no such set is in `V_{ω+ω}`. That is the failure of
Collection. Its effect is that a level does not absorb number quantifiers
placed in front of it. So level 1 is thin, exactly one oracle `Th_ω`
(Theorem 6), and everything of the form "for every `k` there is a witness
in a higher layer", including the truth-step ladder, is pushed up to
level 2. **[paper]** I would expect the analogous ladder to sit at level 1
in a universe with Collection, but that is not defined precisely or
proved here. **[expected]**

## 5b. Test against other small universes

Added 2026-11-27. The first version of §5a claimed that the missing
Replacement axiom is what makes the levels taller than jumps, which
predicts that a universe with Collection has jump-like levels. The
prediction fails. Nameability is what gives jumps (and §5c shows how far
the reverse holds).

**Proposition 9 (nameable universes have jump levels).** Let `M` be a
transitive set, closed under pairing, in which bounded satisfaction is
`Δ₁`, and suppose there is a `Σ₁` partial map `f` from `ω` onto `M`
without parameters. Let `S_n` be the set of true `Σ_n` sentences with
number parameters. The classes are those of Lévy's hierarchy over `M`
(only `∀x ∈ y`, `∃x ∈ y` bounded), closed as in §5a under `∧`, `∨`, `∃`
and quantifiers bounded by a number. Then for
every `n ≥ 1`:

```
the Σ_{n+1} subsets of ω are exactly the sets c.e. in S_n,     S_{n+1} ≡_T (S_n)′,
N_{Σ_{n+1}}^M  ≈  BB^{S_n}      (up to an n·log n rescaling).
```

Collection is not assumed. The first line is close to fine-structure
folklore for structures whose `Σ₁` projectum is `ω`. The reading as a
statement about naming is ours.

*Proof sketch.* Let `∃x ψ(x, m)` be `Σ_{n+1}` with `ψ ∈ Π_n`. It holds iff
there is `e ∈ dom f` with `ψ(f(e), m)`. "`e ∈ dom f`" is `Σ₁`, and
`ψ(f(e), m)` is equivalent to `∀x (x = f(e) → ψ(x, m))`, which is `Π_n`
since `n ≥ 1`. Both are single queries to `S_n`, so the set is c.e. in
`S_n`. Conversely a halting computation with oracle `S_n` is a finite
record whose yes-answers are `Σ_n` facts and whose no-answers are `Π_n`
facts, and finite sequences of witnesses exist in `M`, so "there is a
correct halting record" is `Σ_{n+1}`. The last line is the abstract
theorem (Theorem 5's proof applies to `M`) with `Δ_{n+1}` = computable in
`S_n`. ∎ **[paper, sketch]**

**Case 1: arithmetic, `M = V_ω`.** Nameable, with Collection. Proposition 9
gives the known jump levels `BB^{0^{(n)}}` (`MIDDLE-RUNGS.md`). **[paper]**

**Case 2: the Kripke–Platek universe, `M = L_{ω₁^CK}`.** Nameable: every
element is `Σ₁`-definable from a number. **[classical: `ω₁^CK` is
projectible to `ω`]** It satisfies `Σ₁`-Collection and no more.
**[classical]** Its `Σ₁` sets of numbers are the `Π¹₁` sets, its `Δ₁` sets
the hyperarithmetic ones, and `S_1` is equivalent to Kleene's `O`.
**[classical: Spector, Gandy]** So:

```
level 1 of L_{ω₁^CK}  =  the Π¹₁ rung (Busy Beaver over hyperarithmetic oracles)
level n+1             ≈  BB^{O^{(n-1)}}                 (n ≥ 1)
```

and naming over the whole Kripke–Platek universe is the limit of the
`BB^{O^{(n)}}`. It sits strictly above the `Π¹₁` rung and `BB^O`, and
strictly below `BB^{O^{(ω)}}` and the `Σ¹₂` rung, since `O^{(ω)}` is `Δ¹₂`.
**[paper, from Proposition 9 and `SECOND-ORDER-RUNGS.md`]** Here the
levels are jumps. This case does not test the old prediction, since
`L_{ω₁^CK}` has only `Σ₁`-Collection; Case 3 is the real test. What
Proposition 9 shows is that nameability is enough for jump levels. This also places a new scheme on the ladder: Rayo-style
naming over the Kripke–Platek universe is "the `Π¹₁` rung followed by `ω`
jumps".

A side check: `Σ₂` over `L_{ω₁^CK}` is the class of sets c.e. in `O`,
which is not closed under `∀n ∈ ω`. That matches the failure of
`Σ₂`-Collection there. So "a level absorbs number quantifiers exactly
when Collection holds at that level" is consistent with this case too.

**Case 3: the universe of second-order arithmetic, `M = HC`** (the
hereditarily countable sets). Not nameable: it contains every real. It
satisfies full Collection. **[classical]** Its `Σ_n` sets of numbers are
the `Σ¹_{n+1}` sets, so level `n` is the `Σ¹_{n+1}` rung, Busy Beaver over
`Δ¹_{n+1}` oracles. **[classical translation; rungs from
`SECOND-ORDER-RUNGS.md`]** These levels are not jumps: `Δ¹_{n+2}` is
closed under the jump and the hyperjump and has no greatest degree, so it
is far more than what is computable from a complete `Σ¹_{n+1}` set.
**[classical]** **So Collection does not make the levels jumps, and the
prediction fails.**

**Case 4: `V_{ω+ω}`.** Not nameable, no Collection. Levels not jumps
(§5a), and level 1 thin.

| universe | every element named by a number | Collection | levels above the first |
|---|---|---|---|
| `V_ω` (arithmetic) | yes | yes | jumps |
| `L_{ω₁^CK}` (Kripke–Platek) | yes | `Σ₁` only | jumps |
| `HC` (second-order arithmetic) | no | yes | not jumps: Busy Beaver over `Δ¹_{n+1}` |
| `V_{ω+ω}` (Zermelo) | no | no | not jumps: Busy Beaver over `Δ_n` |

**The rule after the test.** In all four cases the levels are jumps
exactly when the universe is nameable. Proposition 9 proves one direction:
nameable implies jumps. Collection decides something else: whether a level
absorbs number quantifiers, and so how much lands at level 1. The other
direction is taken up in §5c. It is false as stated.

## 5c. The converse to Proposition 9

Added 2026-11-28. The question left open in §5b: if the levels of a
universe are jumps, must the universe be nameable? The answer is no. What
is true instead is in three parts. Throughout, `M` is as in Proposition 9
and `J_n` is the statement

```
J_n :   the Σ_{n+1} subsets of ω over M are exactly the sets c.e. in S_n.
```

"The levels above the first are jumps" means `J_n` for every `n ≥ 1`.

**Proposition 10 (naming at a higher level is enough from there on).**
Suppose there is a `Σ_k` partial map from `ω` onto `M` without parameters,
`k ≥ 1`. Then `J_n` holds for every `n ≥ k`.

*Proof.* As for Proposition 9. For `ψ ∈ Π_n` with `n ≥ k`, "`e ∈ dom f`"
is `Σ_k`, hence one query to `S_n`, and `∀x (x ≠ f(e) ∨ ψ(x, m))` is
`Π_n` because "`x ≠ f(e)`" is `Π_k`. The other inclusion does not use `f`.
∎ **[paper]** So the dividing line is not at level 1 in particular. A
universe can fail to be nameable by `Σ₁` maps and still have jumps from
level `k` on. I have no natural example with `k > 1`.

**Proposition 11 (named witnesses suffice exactly when the universe is
nameable).** Let `f` be a parameter-free definable partial map from `ω`
into `M` whose range contains `ω`. The following are equivalent.

1. `f` is onto `M`.
2. Every true statement `∃x ψ(x, m)`, with `ψ` any formula and `m` a
   number, has a witness of the form `f(e)`.

*Proof.* (1) gives (2) at once. Assume (2) and let `H` be the range of
`f`. A parameter `f(e)` from `H` can be replaced by the number `e`, so (2)
is the Tarski–Vaught test and `H` is an elementary submodel of `M`. For
`x = f(e)` in `H` the statement "`f(e) = x`" holds in `M`, hence in `H`.
So `H` satisfies "every `x` is `f(e)` for some number `e`". By
elementarity `M` satisfies it too. ∎ **[paper]**

This is the sense in which the converse is true. Proposition 9 gets jumps
by replacing "there is an `x`" with "there is a number `e`", and that
replacement works at every level only in a nameable universe. A
non-nameable universe with jump levels has to get them some other way. It
also shows that nameability is a property of the theory of `M` alone: two
universes with the same true sentences are both nameable or both not.

**Proposition 12 (Collection above level 1 rules jumps out).** Suppose
`ω ∈ M` and the `Σ_{n+1}` subsets of `ω` are closed under `∀m ∈ ω`, as
they are when `M` satisfies `Σ_{n+1}`-Collection. Then `J_n` fails.

*Proof.* Suppose `J_n`. The set of pairs `(e, m)` such that machine `e`
with oracle `S_n` halts on `m` is c.e. in `S_n`, so `Σ_{n+1}`. By the
closure assumption, the set `Tot` of `e` whose machine halts on every `m`
is `Σ_{n+1}`, so c.e. in `S_n` by `J_n` again. But `Tot` is complete for
`Π₂` relative to `S_n` and is not c.e. in `S_n`. ∎ **[paper; the last
fact is classical]**

This accounts for Case 3 directly: `HC` has full Collection and contains
`ω`, so no level is a jump, whatever is or is not nameable. Arithmetic
escapes because `ω ∉ V_ω`. The Kripke–Platek universe escapes because its
Collection stops at `Σ₁`, which is the side check in Case 2. Together with
Proposition 9 this gives a fact that needs no recursion theory to state:
a nameable universe containing `ω` cannot satisfy `Σ₂`-Collection.

**Counterexample to the converse.** Let `α = ω₁^CK`, let `c` be a Cohen
real generic over `L_α` (meeting every dense subclass of the poset that is
first-order definable over `L_α` with parameters; such `c` exist since `L_α`
is countable),
and let `M = L_α[c]`.

- *`M` is not nameable, at any level.* If `c` were definable in `M`
  without parameters by `χ`, some finite part `p` of `c` would force
  `χ(ċ)`. Flip one bit of `c` beyond `p` to get `c′`. Then `c′` is generic,
  extends `p`, and `L_α[c′] = M`, so `χ(c′)` holds in `M` too. So `χ` does
  not define `c`. In fact `M` is not even pointwise definable.
- *The levels of `M` are jumps.* For a `Σ_n` sentence `σ` with number
  parameters, `M ⊨ σ` iff some condition forces `σ`, since by the same
  bit-flipping no two conditions disagree about `σ`. Forcing for `Σ_n`
  sentences is `Σ_n` over `L_α`, for Cohen's strong forcing with `∧`,
  `∨`, `∃` primitive and `p ⊩ ¬φ` iff no `q ≤ p` forces `φ`. The choice
  matters here, because levels do not absorb a universal quantifier over
  the countably many conditions: with strong forcing that quantifier only
  appears where it turns `Σ_{n-1}` into `Π_n`, while the shortcut
  `φ ∨ ψ := ¬(¬φ ∧ ¬ψ)` would put it in front of a `Σ_n` relation and
  break the count. **[classical ingredients; rechecked in the independent
  check, §9]** So every `Σ_n` set of numbers
  over `M` is `Σ_n` over `L_α`. Conversely `L_α` is a `Σ₁` class of `M`,
  and relativising to it keeps a `Σ_n` formula `Σ_n`, so every `Σ_n` set
  of numbers over `L_α` is `Σ_n` over `M`. So `M` and `L_α` have the same
  `Σ_n` sets of numbers and equivalent `S_n`, for every `n`, and `J_n`
  transfers from `L_α` (Case 2).

So `L_{ω₁^CK}[c]` has exactly the levels of the Kripke–Platek universe,
the `Π¹₁` rung and then `ω` jumps, and no naming map. **[paper, sketch;
independently checked 2026-11-28, see §9. It uses the truth lemma for this
amount of genericity and that `L_α[c]` is the set of values of names, both
standard for generics over admissible `L_α`.]** The reason is
plain: the generic real adds nothing that a sentence about numbers can
see, so the nameable inner universe `L_α` still decides everything.

| universe | every element named by a number | Collection | levels above the first |
|---|---|---|---|
| `L_{ω₁^CK}[c]`, `c` Cohen generic | no | `Σ₁` only **[classical]** | jumps |

**The rule now.** Three statements replace "jumps exactly when nameable".

1. Nameable implies jumps, from the level of the naming map on
   (Propositions 9 and 10).
2. `Σ_{n+1}`-Collection in a universe containing `ω` implies level `n+1`
   is not a jump (Proposition 12).
3. Jumps do not imply nameable (the counterexample). What jumps do need,
   if they come from named witnesses at every level, is nameability
   (Proposition 11). In the
   counterexample they come instead from a nameable inner universe that
   decides every sentence about numbers.

A guess at the exact rule: the levels are jumps from some point on exactly
when `M` *matches* some nameable universe at every level, in the sense
defined below (the same `Σ_n` sets of numbers). One direction is trivial. The other is reduced to a
question about level 1 below and proved for constructible universes.
`V_{ω+ω}` is covered by neither 1 nor 2: it is not nameable and has no
Collection, and its levels fail to be jumps for the reason in §5a
(Theorem 7).

### Toward the exact rule

Added 2026-11-28. Two notions, which must be kept apart:

- `M` and `N` *agree at level n* if they have the same true `Σ_n`
  sentences with number parameters, so `S_n^M = S_n^N`.
- `M` and `N` *match at level n* if they have the same `Σ_n` sets of
  numbers. Then `S_n^M ≡_m S_n^N`, since each is complete for that class.

Agreeing implies matching, not conversely. `L_α[c]` and `L_α` match at
every level but do not agree at level 2: "`∃x (x ⊆ ω ∧ x ∉ L)`" is `Σ₂`
and true only in `L_α[c]`. They do agree at level 1.

**Proposition 13 (with jumps, level 1 decides everything).** Suppose `M`
and `N` both satisfy `J_n` for every `n ≥ 1` and agree at level 1. Then
for every `n`, `S_n^M ≡_T S_n^N` and they have the same `Σ_n` sets of
numbers, so they match at every level.

*Proof.* Induction on `n`. If `S_n^M ≡_T S_n^N`, then by `J_n` on both
sides the `Σ_{n+1}` sets of numbers are the sets c.e. in either one, so
they are the same sets. Also `S_{n+1}^M ≡_T (S_n^M)′ ≡_T (S_n^N)′ ≡_T
S_{n+1}^N`. ∎ **[paper]**

So the guess comes down to one question about level 1:

> **(Q)** If `M` has jump levels, is there a nameable `N` that agrees with
> `M` at level 1?

(Agreeing at level 1 could be weakened to matching at level 1 together
with `S_1^M ≡_T S_1^N`, which is all the proof uses.)

The hypothesis that `M` has jump levels cannot be dropped. Under `V = L`,
`HC = L_{ω₁}`, and the `Σ₁` hull of the empty set in `L_{ω₁}` collapses to
`L_δ` with `δ = δ¹₂`. That `L_δ` is nameable and agrees with `HC` at level
1. **[classical]** But `HC` has no jump levels (Case 3), and `L_δ` does
(Proposition 9), so the two do not even match at level 2. Agreeing at level 1
is not enough by itself. It is enough when both sides have jumps.

**Proposition 14 (the rule holds for constructible universes).** Let
`M = L_α`, `α > ω` a limit, and suppose its levels are jumps. Then there
is a `β ≤ α` such that `L_β` is nameable, agrees with `L_α` at level 1,
and matches it at every level. So for `L_α` the guess holds.

*Proof.* `L_α` has `Σ₁` Skolem functions without parameters, by taking
`<_L`-least witnesses. **[classical: Jensen; cleanest for the `J_α`
hierarchy]** So the set `H` of elements `Σ₁`-definable from numbers is a
`Σ₁`-elementary substructure of `L_α`. It collapses to some `L_β`
(condensation), with numbers fixed, so `L_β` agrees with `L_α` at level 1.
Every element of `L_β` is the value of a `Σ₁` Skolem term at a number,
which gives a parameter-free `Σ₁` map from `ω` onto `L_β`. So `L_β` is
nameable and has jump levels by Proposition 9. Proposition 13 then gives
matching at every level. ∎ **[paper, from classical fine structure]**

In the counterexample above, `L_α[c]` agrees with `L_α` at level 1 and
matches it at every level,
which is already nameable, so the guess holds there too. What is missing
in general is a substitute for Skolem functions. Without a definable
well-order the `Σ₁` hull of the empty set need not be `Σ₁`-elementary, and
I do not see how to build `N` from `M`. **[open]** A counterexample to
the guess would need a universe with jump levels whose level-1 class is
not the level-1 class of any nameable universe.

### What is still open

Which sets of numbers are `Δ_n` over `V_{ω+ω}` for `n ≥ 2`, in terms not
mentioning `V_{ω+ω}`. Under `V = L` I would expect the `Δ_n` sets to be
the sets in `L_{σ_n}`, with `σ_n` the supremum of the countable ordinals
`Σ_n`-definable over `V_{ω+ω}`, making each level a Busy Beaver over an
initial segment of the constructible reals. Without `V = L` there is no
reason to expect a description by ordinals alone. **[open]**

## 6. Costs

On the two axes of `ASSUMPTION-COST-SCALE.md`, and the belief/proof split
of `SECOND-ORDER-RAYO-II.md` §3:

- **Belief.** `Z` is definite once each `V_{ω+k}` is: that is, once "all
  subsets" is definite for finitely many iterations. That is already
  required from the third-order rung on, and it is where CH lives
  (`LARGE-CARDINALS-AND-THE-LADDER.md` §2.4). So the naming relation
  over `V_{ω+ω}` is not forcing-absolute: "`x = 1` if CH, else `x = 0`" is
  an `L₁` formula over `V_{ω+ω}`. Whether the record `Z` itself changes
  under forcing is open (`CH-AND-NAMING.md` §2 and §3a): a CH-dependent
  formula moves `Z(n)` only if it holds the record at its size. Dropping
  Replacement lowers the universe but buys no extra definiteness.
  **[classical ingredients]**
- **Proof.** ZFC proves `Z(n)` is well defined for all `n`, since
  `V_{ω+ω}` and its truth set are sets. Zermelo set theory does not prove
  that `V_{ω+ω}` exists. **[classical]** So the naming function natural to
  the Replacement-free universe needs an instance of Replacement to be
  proved total, another case of a rulebook not reaching its own record
  (Claim A). **[paper: an informal inference. Inside Zermelo set theory
  the totality statement is not even naturally expressible, since there is
  no truth predicate for the whole universe.]**
- **Large cardinals** move nothing here for growth. With enough Woodin
  cardinals they fix the second-order part against forcing, and by
  Lévy–Solovay they do not fix the rest. **[classical]**

## 7. Bearing on "what if ZFC were inconsistent"

If mathematics retreated to Zermelo or ETCS strength, the intended
universe would be `V_{ω+ω}`-like, and the top of the ladder would be `Z`
and the height steps above it rather than Rayo. Everything from rung 0 to
the finite-order rungs is untouched. The shape of the ladder above is the
same: a fine ladder of truth steps, then height steps. Only the place
where "the universe" is declared to end moves down.

## 8. Open items

1. The description of the `Δ_n` sets for `n ≥ 2` (§5a, end). Related
   work: Kanovei and Lyubetsky (2020) on the reals definable in finite-order
   arithmetic, which shows those sets of reals can be moved freely by
   forcing.
2. Write out §2 item 1 with an explicit symbol count, to get an explicit
   `c` in Theorem 1.
3. Theorem C for base `V_ω` (the claim that `A_k` is naming over
   `V_{ω+k-1}`) is used but only **[expected]**.
4. `H(ω₁)` and `L_{ω₁^CK}` are done in §5b. The converse to
   Proposition 9 is settled in §5c: false as stated, with a partial
   converse. Still open: question (Q) in §5c, which is what the exact rule
   guessed there now depends on (proved for `L_α`, Proposition 14), an
   independent check of the counterexample there, and models of Mac Lane
   set theory that are not of the form `V_λ`.
5. Literature: checked in `ZERMELO-NAMING-LITERATURE.md` (2026-11-27).
   The naming results were not found anywhere. The set-theoretic
   ingredients are known or routine adaptations, as now marked in §5a and
   §5b. Mathias's long paper on Mac Lane set theory was not read and is
   the most likely place for something missed.

## 9. Check log

**2026-11-27, self-check.** A second pass over every claim by the author
of the note, so not an independent check. Changes made:

- *Levels (§5a).* The first version defined the levels "in the liberal
  sense" of `SECOND-ORDER-RUNGS.md`, which closes `Σ_n` under `∀y ∈ ω`.
  That contradicts the section's own main point, since it would make
  "`S′ = E(S)`" a `Σ₁` condition. The definition now closes only under
  quantifiers bounded by a number. This was an error in the statement.
- *Strictness in Theorem 5.* The first version cited Claim B. The formula
  Claim B needs is not visibly `Σ_{n+1}` under the corrected definition.
  Replaced by the route through `BB^{S_n}`. The bound is unchanged.
- *Proposition 4.* The proof now codes the witness by a relation with a
  bounded rank function. The earlier "decoded in `k` layers" argument was
  correct in outcome but did not say why well-foundedness is `Σ¹₁` here.
  The closing remark ("has to mention a power set") was wrong as worded
  and is corrected.
- *Hierarchy shift.* Was **[expected]**. Now has a proof sketch.
- *Vacuity remark.* "The join computes `W`" needed an argument. Added.
- *Theorem 7* uses a variant ladder. Now said explicitly.
- *"Not `Σ₁`"* in the last subsection was asserted. Now justified.

Rechecked and unchanged: §2, Theorems 1 to 3, Theorem 6, Corollary 8, §6.

**2026-11-27, late: the explanation of the tall levels was wrong.** The
subsection "Why the levels are not jumps" said that the missing
Replacement axiom is what makes each level much taller than a jump. A
test against `HC` (§5b, Case 3) refutes that: `HC` satisfies Collection
and its levels are not jumps. The subsection is rewritten, and §5b gives
the corrected rule. No theorem of §5a changes; what changes is the
explanation attached to them.

**2026-11-27, later: the abstract theorem is machine-checked.** The Lean
thread reports that Theorem 1 of `SECOND-ORDER-RUNGS.md` §2 is proved
without `sorry` for an abstract admissible class (PR #43, not merged when
this was written, and not re-verified from this note's side). Two
consequences for Theorem 5 here:

- What is machine-checked is the abstract statement. The classes `Σ_n`
  over `V_{ω+ω}` are **not** instances of it as it is stated. The Lean
  hypothesis asks that every arithmetic `Σ₁` formula belong to the class
  at its own size, and pure `∈` has no `+`, `×` or numerals, so the
  translation costs a constant factor above 1. (Found by the independent
  check, `reviews/ZERMELO-CH-PROOF-CHECK.md` Z3.) Two repairs are open:
  weaken the hypothesis to a linear bound, which gives `A·ℓ + C` with an
  unspecified `A`; or ask only for the few fixed formulas the proof uses.
  Theorem 5 is therefore stated with `A`, and its proof is paper.
  (Update, 2026-12-01: the first repair is now in Lean. `NamingClass` in
  `AbstractNamingLinear.lean` asks only that `Σ₁` be expressible at some
  size, and `linear_naming_theorem` gives slope `max D 1`. What is still
  paper is the instance for `Σ_n` over `V_{ω+ω}`; see §1.)
- The Lean statement gets finiteness from a convention where the variable
  `x_j` costs `j` symbols. This note counts each variable occurrence as
  one symbol (`rayo-notes/convention-notes.md`). Under that convention
  there are infinitely many formulas of each size, but only finitely many
  up to renaming of variables, and renaming does not change which number a
  formula names, so the records are the same finite maxima. An earlier
  version of this paragraph said the two conventions differ by a factor of
  about `log n`. That is wrong: with `x_j` costing `j`, a formula with `m`
  nested live variables has size of order `m²`, so the gap is polynomial.
  The Lean hypotheses are only upper bounds on sizes, so a size function
  closer to this note's should satisfy them, but that has not been
  written out. Until it is, the linear bounds of Theorem 5 are claimed
  for this note's convention on paper only. **[paper]**

**2026-11-27, independent check.** A separate reader checked this note at
commit `32b91e4` (`reviews/ZERMELO-CH-PROOF-CHECK.md`). No proposition
broke. Fixed as a result:

- §6 said "`Z` is not forcing-absolute". Only the naming relation is shown
  to change. Corrected, here and in §0.
- The `log n` claim above.
- Theorem 5 and the Lean theorem, above. The constant 6 in Theorem 5 is
  now `A`.
- Every budget `c + 6·log₂(n+2)` relied on writing `n` in `6·log₂ n`
  symbols of pure `∈`, which is not written out anywhere. The constant is
  now `D` (§1).
- Theorems 1 to 3 cited Claim B, whose statement in `THE-LADDER.md` asks
  the larger scheme to extend the smaller. They now cite the Lean lemma
  that does not need that.
- Theorem 7 is now stated for the Theorem 2 ladder, which Corollary 8
  uses.
- Wording in §0 ("exactly"), §5a item 2, §5b Cases 2 and 3, and §6.

Also added from that report: details in the proof of the two-hierarchies
lemma, and the location of the number parameter in Proposition 4. Neither
changes a statement.

Still resting on unproved or outside steps: the two repairs just
described, the constant `D` (now bounded by 343 in Lean, §1, with the instance step on paper), Theorem C for base `V_ω` (expected), the
`n·log n` rescaling in Theorem 6 (by analogy with the earlier note), and
the equivalence of the two ladder variants (not needed for any theorem
here).

**2026-11-28, converse to Proposition 9.** Added §5c. The rule "jumps
exactly when nameable" stated at the end of §5b on 2026-11-27 was an
observation about four cases and is false in general: a Cohen extension of
the Kripke–Platek universe has jump levels and is not nameable. §5b now
points to §5c. Propositions 10 to 12 are short and were checked line by
line by the author. The counterexample is a sketch and uses the complexity
of forcing over admissible sets without rechecking it.

**2026-11-28, toward the exact rule.** Added Propositions 13 and 14 to
§5c: with jump levels, agreeing at level 1 gives matching at every level,
and the guessed rule holds for every `L_α`. The `HC` example shows the
jump hypothesis is needed. Checked by the author only. The independent
check of §5c was requested on the same day.

**2026-11-28, independent check of §5c.** Report:
a working file (not released)
(not in the repo). The counterexample and Propositions 10 to 12 hold,
including the forcing-complexity step. One error, in "Toward the exact
rule": "agree at level `n`" meant the same `Σ_n` sentences, but `L_α[c]`
and `L_α` differ on a `Σ₂` sentence. Fixed by separating *agree* (same
sentences) from *match* (same sets of numbers). Propositions 13 and 14 now
conclude matching. Also applied: the forcing relation is named, the
genericity condition says "with parameters", and rule item 3 says "at
every level". Not yet applied: the reviewer's remark that the least
transitive model of `ZF⁻` is pointwise definable but nameable at no level
(by Propositions 10 and 12), and a suggested `L_β` example for
Proposition 10 with `k > 1`.

**2026-12-01, Lean: the slope.** Follow-up 4 of
`reviews/RAYO-LEAN-DEFINITIONS-CHECK.md` is done (`ZERMELO-SLOPE-LEAN.md`).
Theorem 5 is now machine-checked with `A = 343` for `n ≥ 2` and `A = 367`
for `n = 1`; §1 updated. The constants `C`, `c` are not computed. The
levels are read syntactically as in §5a, with "bounded by a number"
written `Nat(x) ∧ ∀y ∈ x`.

## Sources

Details and links are in `ZERMELO-NAMING-LITERATURE.md`.

- M. Takahashi, "Δ̃₁-definability in set theory", LNM 255 (1972).
- A. R. D. Mathias, "The strength of Mac Lane set theory", *Ann. Pure Appl.
  Logic* 110 (2001). Not read; cited through the next three.
- Z. McKenzie, "On the relative strengths of fragments of collection"
  (2019), arXiv:1806.08500.
- M. Rathjen, "Power Kripke–Platek set theory and the axiom of choice",
  arXiv:1801.01897.
- C. McLarty, "The large structures of Grothendieck founded on finite order
  arithmetic", arXiv:1102.1773.
- V. Kanovei, V. Lyubetsky, "On the 'definability of definable' problem of
  Alfred Tarski", *Mathematics* 8(12) (2020).
