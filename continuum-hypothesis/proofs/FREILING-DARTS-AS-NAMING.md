# Freiling's darts as a naming game

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](README.md).

Written 2026-11-29. Follow-up to `CONTINUUM-HYPOTHESIS-NOTES.md` §3 (which
mentions Freiling only in passing) and `CH-AND-NAMING.md`. The question: if
Freiling's "two random darts" argument against CH is rewritten as a game
about which reals can be *named* from which, do we get a clean
naming-theoretic version of his intuition, or a precise account of where it
goes wrong?

A status checklist of every result and open step is kept in
`FREILING-Q-CHECKLIST.md`.

Answer in one line: **the naming version is a theorem, and it is
consistent with CH.** Freiling's intuition is correct for every function
that can be named. CH lives entirely in the functions that cannot.

Tags as elsewhere: **[classical]**, **[paper]** argued here and not
independently checked, **[expected]**, **[open]**. A short literature check
(2026-11-29) found only expository work on Freiling's argument (Morton,
arXiv:1311.0545, which locates the failure in "joint independence" but does
not discuss definable functions). I did not find Theorems 3–5 stated in
this form. Theorem 5 is the kind of fact that is probably folklore among
set theorists; treat novelty claims as unchecked.

## 0. In plain language

- **Freiling's axiom** says: however you assign to each real `x` a
  countable set `f(x)`, there are two reals `x`, `y` with `y` not in `f(x)`
  and `x` not in `f(y)`. The dart argument: throw `x`, then `y`; `f(x)` is
  countable so `y` misses it with probability 1; by symmetry `x` misses
  `f(y)` with probability 1. Sierpiński showed the axiom is equivalent to
  CH being false.
- **The naming version.** Take `f(x)` = "the reals that have a name using
  `x`" (a formula of second-order arithmetic with `x` as a parameter).
  There are only countably many names, so this is a legitimate `f`. The
  game asks for two darts, neither nameable from the other.
- **At the first level (analytic names) the darts always win**, in every
  universe, for almost every pair (§2). This is Freiling's argument with
  nothing wrong in it.
- **In Gödel's `L` the darts always lose at the second level** (§3). Every
  real is nameable from *all but countably many* other reals, but each
  real names only countably many. So "the second dart is nameable from the
  first" has probability 0 if you average over the second dart first and
  probability 1 if you average over the first dart first. That is exactly
  Sierpiński's CH counterexample, and in `L` it is a short naming formula.
- **The steering session's guess "random reals have no short name" is the wrong
  lever.** In `L` a random dart *is* nameable from almost every other
  real. What is always true is the other half: no real names more than
  countably many others. The failure is not about name length; it is
  that "nameable from" is not a measurable relation.
- **The level-2 game is won exactly when some real is not in `L`**
  (Theorem 3). A single Cohen real over `L` is enough, and CH still holds
  there. So winning at level 2 says something about `L`, not about the
  continuum.
- **Strongest form (Theorem 5).** Add `ℵ₁` Cohen reals to `L`. CH holds,
  and the darts beat *every* function definable from ordinals and a real,
  that is, every function anyone could write down in the language of set
  theory with a real parameter. Freiling's counterexample still exists
  (CH holds), but it has no name. No large cardinals are needed.
- **So the right reading of Freiling:** "there is no *nameable* anti-dart
  function" is a theorem in suitable universes and fully consistent with
  CH. Freiling's argument silently extends this from nameable functions to
  all functions, and that extension is equivalent to ¬CH.
- **Second pass (§8a):** at the `Σ¹₂` level the question is settled. A
  `Σ¹₂(a)` anti-dart function exists iff every real is in `L[a]`, iff the
  reals have a `Σ¹₂(a)` well-order. A counterexample is the same thing as
  a nameable "`ℵ₁`-like" ordering of the reals (Lemma 7). The open part
  starts at `Π¹₂`, where countable definable sets can contain reals that
  cannot be named.
- **Third pass (§8b):** the same proof works whenever the function's graph
  comes from a tree on ordinals (Mansfield). With sharps this covers the
  third level: such a function forces an `OD` well-order of the reals. A
  "no" to Q can only live in a universe without sharps, such as
  Kanovei–Lyubetsky's.
- **Fourth pass (§8c):** the Kanovei–Lyubetsky model turned out not to be a
  test case (it is `L[b]` for one real). Any product of `ℵ₁` copies of one
  forcing kills every anti-dart function definable from a real, with no
  homogeneity needed. So a "no" to Q has to come from an iteration, and the
  Sacks iteration is the candidate.
- **Fifth pass (§8d):** a general criterion (Theorem 13). If every
  countable definable set built from an inner model's reals stays inside
  that model, there is no anti-dart function. In the Sacks iteration this
  reduces Q to one lemma (an iteration version of a 2016 Kanovei–Lyubetsky
  theorem), which I could not find in the literature.
- **Sixth pass (§8e):** I proved the one-Sacks-real case with parameters.
  For the Sacks iteration, the needed lemma follows from two facts about
  Sacks iterations. One is a homogeneity lemma, and the other note on CH
  (PR #54) depends on the same one. So Q looks true in every natural test
  model so far.
- **Seventh pass (§8f):** the homogeneity lemma is a theorem of Kanovei's,
  and the degree fact is Schilhan's. So in the Sacks iteration no anti-dart
  rule definable from a real exists, modulo one classical equivalence I
  have not reread. Four test families checked, none refutes Q.
- **Eighth pass (§8g):** assume the countable-definable-set property holds
  for every parameter (it holds in every model tested). Then Q can only
  fail through an ill-founded, totally ordered system of definability
  degrees, and no such model is known.
- **Ninth pass (§8h):** the odd structure needs two properties that pull
  against each other: few definable reals everywhere, and total
  comparability of definability degrees. Every known model has one or the
  other, never both. One incomparable pair of Cohen reals would rule it
  out.
- **Tenth pass (§8i):** in the odd structure, every degree would be the
  limit of a descending sequence of Cohen-generic degrees, and no
  countable set defined from a real could lie above that real. This is a
  precise target for either a construction or a contradiction.
- **Eleventh pass (§8j):** in the odd structure, the bottom degree is
  exactly the definable reals. All the inner models above it share the
  same cardinals and the same continuum, so the structure is a sinking
  chain of generic extensions. That points at the theory of descending
  generic extensions as the next tool.
- **Twelfth pass (§8k):** the descending-chain route fails, because
  ordinary Cohen extensions already have that local shape. Any
  contradiction must use the global order. That order forces definable
  coding into Cohen reals on a non-meager set. Whether such coding can
  coexist with the working assumption is now a forcing-construction
  question.
- **Thirteenth pass (§8l):** in the one-step coding test, the working
  assumption survives, but that model is not of the odd shape. Ordinary
  coding cannot produce the odd structure. What remains is one
  standard-looking question about HOD: can the definability "filter" of a
  real carry more information than the real itself?
- **Fourteenth and fifteenth passes (§8m, §8n):** in the odd structure,
  almost every real must hide a definable real from the model it
  generates, and one definable "coder" function does this uniformly. Every
  remaining route leads back to the HOD question above, now called
  Question V.
- **Sixteenth pass (§8o), the headline:** under the working assumption,
  a counterexample to Q needs `ω₁` to be inaccessible in every `L[r]`.
  This gives a consistency-strength lower bound of an inaccessible
  cardinal. Under `CODE`, Q holds whenever `ω₁` is the same as in some
  `L[r]`. Models of `V = L[r]` satisfy Q by a separate argument.
- **Stopping point (§8p):** the work is frozen after a three-pass budget.
  One question is open (Question V): when `ω₁` is inaccessible to reals,
  can the model `HOD_a(y)` be strictly bigger than `HOD_a[y]` for almost
  every real `y`? A "no" proves Q under the working assumption. A referee
  brief is in `reviews/FREILING-Q-REFEREE-BRIEF.md`.
- **Finite shadows do not see CH** (§6). With `N`-bit darts and sets of
  size `s`, the dart argument is a counting fact in every universe. The CH
  counterexample needs sets of size about `2^N/2`, so it has no finite
  trace. But in `L`, even "the first `N` bits of the second dart have a
  short name from the first dart" is already non-measurable.

## 1. Set-up

**AX (Freiling 1986).** For every `f : ℝ → [ℝ]^{≤ℵ₀}` there are `x, y` with
`y ∉ f(x)` and `x ∉ f(y)`. **[classical]** ZFC ⊢ AX ↔ ¬CH (Sierpiński
1919 for the combinatorics, Freiling 1986 for the formulation).

- ¬CH ⇒ AX: take `ℵ₁` reals `x_α`. `⋃_α f(x_α)` has size `ℵ₁ < 2^ℵ₀`, so
  some `y` avoids all of them. `f(y)` is countable, so some `x_α ∉ f(y)`.
- CH ⇒ ¬AX: well-order `ℝ` in type `ω₁` and set `f(x) = {z : z ≤ x}`.

**Where the darts argument uses something.** Let
`R_f = {(x, y) : y ∈ f(x)}`. Every vertical section `(R_f)_x = f(x)` is
countable, so null. The argument concludes that `R_f` and its transpose are
null in the plane, which is Fubini, which needs `R_f` measurable. For the
CH well-order, `R_f` has countable vertical sections and co-countable
horizontal sections, so it is not measurable; its two iterated integrals
are 0 and 1. **[classical]**

**Naming relations.** For `k ≥ 1`, say `y ⊆ ω` is *level-`k` nameable from
`x`* if `y = {n : φ(n, x)}` for some `Σ¹_k` formula `φ` of second-order
arithmetic (number constants allowed, so the name is a finite string). Let

```
f_k(x) = {y : y is level-k nameable from x},     R_k = R_{f_k}.
```

`f_k(x)` is countable. The *level-`k` dart game* `DA_k` is AX for `f_k`:
there are `x, y`, each not level-`k` nameable from the other. Its measure
form `MDA_k`: almost every pair `(x, y)` is such a pair.

The boldface game `DA_k(bold)` allows a real parameter: for every `a`, AX
holds for `x ↦ f_k(x ⊕ a)`.

Two facts used throughout. **[classical]**

- (Shoenfield) A `Σ¹₂(x)` set of numbers is in `L[x]`. So `f_2(x) ⊆ L[x]`.
- (Addison; Moschovakis 5A) Under `V = L[a]` the canonical well-order
  `<_{L[a]}` of the reals is a *good* `Σ¹₂(a)` well-order: the real coding
  the set of predecessors of `x` is `Δ¹₂(x ⊕ a)`, uniformly. Hence
  `y <_{L[a]} x` implies `y ∈ f_2(x ⊕ a)`; in `L`, `y <_L x` implies
  `y ∈ f_2(x)`, with name "the `n`-th predecessor of `x`" of length
  `c + O(log n)`.

## 2. Level 1: the darts always win

**Proposition 1 (ZFC).** `MDA_1` holds: for almost every `(x, y)`, neither
is level-1 nameable from the other. Likewise boldface.

*Proof.* For a fixed formula `φ_e`,
`{(x, y) : ∀n (n ∈ y ↔ φ_e(n, x))}` is a countable intersection of sets of
the form `(A ∩ B) ∪ (A' ∩ B')` with `A, A'` analytic or co-analytic, so it
lies in the σ-algebra generated by the analytic sets. These are
universally measurable (Lusin). `R_1` is a countable union of such sets,
so measurable. Its vertical sections are countable, so `R_1` is null by
Fubini; so is its transpose. ∎ **[classical ingredients; assembly
paper]**

This is Freiling's argument, correct as stated. In effectivised form it is
van Lambalgen-style mutual randomness, one level up.

## 3. Level 2 in `L`: the darts always lose

**Proposition 2 (`V = L`).** For all `x ≠ y`, `x ∈ f_2(y)` or
`y ∈ f_2(x)`. Hence `DA_2` fails. Moreover

```
∫_x ∫_y 1[y ∈ f_2(x)] = 0,      while      μ{x : y ∈ f_2(x)} = 1 for every y.
```

*Proof.* `<_L` is total, and `y <_L x ⇒ y ∈ f_2(x)` by goodness. The first
integral is 0 because `f_2(x)` is countable. For the second, `{x : y <_L x}`
is co-countable. ∎ **[classical]**

In naming terms: **in `L`, every real can be named, at level 2, from all
but countably many reals, yet no real names more than countably many.**
Sierpiński's counterexample is not exotic in `L`: it is the naming
relation itself, at the first level where names may quantify over reals.

## 4. Exactly when the level-2 game is won

**Theorem 3 (ZFC).**

1. `DA_2` holds iff `ℝ ⊄ L`.
2. `DA_2(bold)` holds iff `ℝ ⊄ L[a]` for every real `a`.

*Proof of 1.* (⇒) If `ℝ ⊆ L`, Proposition 2 applies in `V` (the `Σ¹₂`
definitions are absolute between `L` and `V` by Shoenfield).

(⇐) Let `a ∉ L`.

- *Case `ℝ ∩ L` uncountable.* `f_2(a)` is countable, so pick
  `y ∈ L \ f_2(a)`. Then `f_2(y) ⊆ L[y] = L ∌ a`. So `(a, y)` wins.
- *Case `ℝ ∩ L` countable.* Then `ω₁^L` is countable. Take `x` Cohen
  over `L` (the dense open sets coded in `L` are countably many). Cohen
  forcing is ccc, so `ω₁^{L[x]} = ω₁^L` and `ℝ ∩ L[x]` is countable; take
  `y` Cohen over `L[x]`. By the product lemma `x` is Cohen over `L[y]`.
  So `x ∉ L[y] ⊇ f_2(y)` and `y ∉ L[x] ⊇ f_2(x)`. ∎

*Proof of 2.* The same, relativised to `L[a]`, using the good `Σ¹₂(a)`
well-order for (⇒) and replacing `L` by `L[a]` in both cases of (⇐). ∎
**[paper; all ingredients classical]**

**Corollary.** `DA_2` and `DA_2(bold)` are consistent with CH, with no
large cardinals: `L[c]` for one Cohen real satisfies CH and `DA_2`;
`L[G]` for `ℵ₁` Cohen reals satisfies CH and `DA_2(bold)` (every real lies
in `L[G↾A]` for a countable `A`, which misses later coordinates). The
measure form `MDA_2` follows from `Σ¹₂` Lebesgue measurability by the
argument of Proposition 1, so it too is consistent with CH (with large
cardinals, §5; I have not checked whether the Cohen model of Theorem 5
has `Σ¹₂` measurability, so I do not claim it there). **[paper]**

So the level-2 game measures "how far the reals are from `L`", not the
size of the continuum.

## 5. Every nameable function loses, and CH still holds

**Theorem 4 (large cardinals).** If there are infinitely many Woodin
cardinals with a measurable above, then for every `f` whose graph `R_f` is
in `L(ℝ)` (in particular every projective `f`, every `f_k`), almost every
pair beats `f`. This survives forcing CH by σ-closed forcing, which adds no
reals and so leaves `L(ℝ)` and its measurability unchanged.

*Proof.* Under these hypotheses every set of reals in `L(ℝ)` is Lebesgue
measurable (AD in `L(ℝ)`); apply Fubini as in Proposition 1. ∎
**[classical ingredients]**

So under large cardinals plus CH, the darts beat every function a working
mathematician can define, and the only losing function is non-definable.
The next theorem gets the same picture with no large cardinals, for the
existence form.

**Theorem 5 (ZFC).** Let `G` add `ℵ₁` Cohen reals `⟨c_β : β < ω₁⟩` to `L`.
In `L[G]`, CH holds, and AX holds for every `f` that is ordinal-definable
from a real parameter `a` (and more generally from a countable sequence of
reals and ordinals).

*Proof.* CH: `L` has GCH, and the forcing has size `ℵ₁` and is ccc.
**[classical]** Fix `f` defined by `ψ` from ordinals and `a`. Then
`a ∈ L[G↾A]` for a countable `A ⊆ ω₁`. Pick `β ∉ A` and put
`M = L[G↾(A ∪ {β})]`. For `γ ∉ A ∪ {β}`, split
`L[G] = M[c_γ][G']` with `G'` generic for the remaining coordinates, a
forcing in `L` that is weakly homogeneous. So the statement
"`c_γ ∈ f(c_β)`", whose parameters lie in `M[c_γ]`, holds in `L[G]` iff
`M[c_γ] ⊨ χ(c_γ)` for a formula `χ` (the forcing translation) that does
not depend on `γ`. By the forcing theorem over `M`, if `χ(c_γ)` held, some
`s ⊂ c_γ` would force `χ(ċ)` for Cohen `ċ`; then every fresh `γ'` with
`s ⊂ c_{γ'}` (there are `ℵ₁` of them, by density) has `c_{γ'} ∈ f(c_β)`,
contradicting countability of `f(c_β)`. So `c_γ ∉ f(c_β)` for every fresh
`γ`. Choose one fresh `γ`; by the same argument with roles swapped,
`c_β ∉ f(c_γ)`. ∎ **[paper; standard homogeneity argument]**

In `L[G]` the Freiling counterexample exists (CH), but **it is not
definable from ordinals and any real**. Freiling's intuition is exactly the
statement that the anti-dart function is not nameable, and in `L[G]` that
statement is true.

## 6. Finite shadows

**Counting version (ZFC, every level).** On `N`-bit strings, if every
`f(x)` has at most `s` elements, the fraction of ordered pairs `x ≠ y`
with `y ∈ f(x)` or `x ∈ f(y)` is at most `2s/(2^N − 1)`, with equality
when the "`y ∈ f(x)`" digraph has no 2-cycles. With
`s = 2^{O(n)}` (names of length at most `n`), the darts win with
probability `1 − 2^{O(n)−N}`. **[classical]** This is "random strings have
no short names", and it is the finite content of Freiling's argument.

**The CH counterexample has no finite shadow.** A finite counterexample
(every pair losing) needs a tournament, so average `|f(x)|` about
`2^N/2`. The infinitary counterexample has all sets countable, so
negligible in measure; finite truncation turns "countable" into "half of
everything". The gap between countable and `ℵ₁` that CH is about is
invisible in any finite game. **[paper; elementary]**

**But measurability fails already for truncated darts in `L`.**
**Proposition 6 (`V = L`, sketch).** There is `c` such that for every
`N`, the event

```
E_N = {(x, y) : y↾N has a level-2 name from x of length ≤ c + 2 log₂ N}
```

has iterated measure `∫_x ∫_y 1_{E_N} ≤ N^{O(1)} 2^{−N}` but outer measure
1.

*Sketch.* Along `<_L`, build `g_N : ℝ → 2^N` whose fibres each meet every
closed set of positive measure (a Bernstein-type recursion; at stage `α`
handle the `α`-th closed set and also assign the `α`-th real, so `g_N(x)`
is fixed by a stage below the `L`-rank of `x` and is `Δ¹₂(x)` uniformly
in `N`). Then `y↾N = g_N(x)` is one of the events in `E_N`; fibres of
full outer measure make `E_N ∩ (ℝ × [σ])` have outer measure `2^{−N}` for
each `σ`, and these add up to 1 because the `[σ]` partition is measurable.
The iterated bound is the counting version. ∎ **[paper, sketch]**

So "short name" plus "finite precision" does not rescue the dart argument
in `L`: as soon as names quantify over reals, even the `N`-bit game has no
joint probability. Finite brute force (the steering session's idea 3) would see only
the counting version.

## 7. What this pins down

- **Freiling's argument is correct exactly on measurable `R_f`.** For
  nameable `f` that means: always at level 1; at level 2 iff `Σ¹₂` sets are
  measurable; for all of `L(ℝ)` under large cardinals; for all `OD(ℝ)`
  functions (existence form) in `L[G]`.
- **None of these implies ¬CH.** Every one of them holds in some CH
  universe (Theorems 3–5). The step from "no nameable anti-dart function"
  to "no anti-dart function at all" is the whole of ¬CH.
- **A new CH-sensitive invariant.** Let the *Freiling cost* of a universe
  be the least definability level of a counterexample to AX. It is
  `∞` (none exists) under ¬CH; level 2, a short `Σ¹₂` formula, in `L`;
  beyond `L(ℝ)` under large cardinals plus CH; beyond `OD(ℝ)` in `L[G]`.
  It is never level 1. This puts a number on "how unnatural the CH
  counterexample is" in a given universe, in the spirit of
  `ASSUMPTION-COST-SCALE.md`.
- On the ladder: none of this moves a naming *record*. All the statements
  are about reals and sets of reals, and by `AXIOMS-THAT-DECIDE-CH.md` §4a
  (Prop A) CH is conservative for second-order naming facts anyway.

## 8. Next attack

**Question Q.** If a universe has a Freiling counterexample `f` that is
`OD(ℝ)` (or projective), must it have an `OD(ℝ)` (projective, a few
levels up) well-order of the reals in type `ω₁`?

The converse is trivial (a definable well-order of type `ω₁` is a
definable counterexample). If Q holds, the Freiling cost *equals* the cost
of well-ordering the reals in type `ω₁`, and the darts game becomes
literally "can the reals be enumerated by a nameable `ω₁`-sequence?". That
is the naming-theoretic content of CH that Freiling was pointing at.

What I already see:

- From a counterexample, `x ⊑ y ⟺ x` is reachable from `y` in finitely
  many `f`-steps gives a definable total preorder whose initial segments
  are countable. Its quotient is an `ℵ₁`-like linear order, but nothing
  forces it to be well-founded, and the classes need not have definable
  elements. So the naive reduction fails at two points.
- The second failure is real in general: Kanovei and Lyubetsky built
  forcing extensions of `L` with a countable `Π¹₂` set of reals containing
  no `OD` element. **[classical; not reread for this note]**

**First concrete step.** Work in the Kanovei–Lyubetsky model (or a
Jensen-style extension with a countable definable non-`OD`-element set, the
same technology as `SECOND-ORDER-RECORDS-ACROSS-UNIVERSES.md` §2b–2d) and
ask whether it has a projective Freiling counterexample. Two outcomes:

1. It has one, but no projective well-order of the reals: then Q fails,
   and the Freiling cost is a new invariant, strictly finer than
   definable well-orders.
2. It has none: then the proof should show *why* (for instance, that a
   projective counterexample forces every real into a countable
   projectively-definable set below it), which is the reduction Q needs.

In parallel, a cheap number: write the `Σ¹₂` formula for "`y ≤_L x`" in
the primitives of `ch-naming/ch_formula.py` and count symbols, giving the
size of the cheapest anti-dart function in `L` next to CH's 535.

## 8a. First pass on Question Q

Added 2026-11-29 (second pass, same thread). Outcome: **Q is true at the
`Σ¹₂` level, with no shift.** There the Freiling cost and the cost of
well-ordering the reals are the same thing. Above `Σ¹₂`, Q breaks into two
precise sub-questions, and the obstruction can be named.

**Lemma 7 (a counterexample is a preorder).** At every level `Σ¹_n`
(`n ≥ 1`) and at `OD(ℝ)`, the following are equivalent with the same
parameters:

1. a counterexample `f` to AX whose graph `R_f` is in the class;
2. a total preorder `⊑` of `ℝ` in the class in which every initial
   segment `I(y) = {x : x ⊑ y}` is countable (an *`ℵ₁`-like preorder*).

*Proof.* (2 ⇒ 1) `f(y) = I(y)`. Every pair is comparable, so every pair
loses. (1 ⇒ 2) Put `x ⊑ y` iff `x` is reached from `y` by a finite chain
`y = z₀, z₁ ∈ f(z₀), …, z_k = x`. This is reflexive and transitive. It is
total because `y ∈ f(x)` or `x ∈ f(y)`. `I(y)` is a countable union of
countable sets. "There is a finite chain", with the chain coded by a real,
adds one real quantifier to `R_f`, so the class is preserved for
`n ≥ 1`. ∎ **[paper; elementary]**

So the darts game is exactly the question **"is there a nameable
`ℵ₁`-like ordering of the reals?"** Q asks whether such an ordering can
be improved to a nameable *well*-ordering. There are two steps:

```
OD well-order of ℝ in type ω₁
   ⇒ (Q2?)  OD ω₁-sequence of countable sets covering ℝ
            (equivalently: an OD prewellorder of ℝ with countable initial segments)
   ⇒ (Q1?)  OD ℵ₁-like preorder of ℝ
   ⇔        OD Freiling counterexample.
```

The forward arrows are trivial. (For the middle equivalence: from a cover
`⟨C_α⟩`, rank `x` by the least `α` with `x ∈ C_α`; from such a
prewellorder, take `C_α` = the `α`-th initial segment.) Q1 asks whether
well-foundedness comes for free. Q2 asks whether the countable pieces can
be well-ordered uniformly. **[paper]**

**Theorem 8 (Q at level 2).** Suppose `f` is a counterexample to AX whose
graph is `Σ¹₂(a)`. Then `ℝ ⊆ L[a]`, so the good `Σ¹₂(a)` well-order of
`L[a]` well-orders all the reals. Conversely, `ℝ ⊆ L[a]` gives a
`Σ¹₂(a)` counterexample. So, with the parameter fixed,

```
Σ¹₂(a) Freiling counterexample  ⟺  ℝ ⊆ L[a]  ⟺  Σ¹₂(a) well-order of ℝ in type ω₁.
```

*Proof.* For each `x`, `f(x)` is a countable `Σ¹₂(a, x)` set, so
`f(x) ⊆ L[a, x]` by Mansfield–Solovay (a `Σ¹₂(b)` set with an element
outside `L[b]` contains a perfect set). **[classical]** Suppose some
`y ∉ L[a]`.

- *`ℝ ∩ L[a]` uncountable.* Pick `x ∈ L[a] \ f(y)`. Then
  `f(x) ⊆ L[a, x] = L[a] ∌ y`, so the pair `(x, y)` wins, a contradiction.
- *`ℝ ∩ L[a]` countable.* As in Theorem 3, take `x`, `y` mutually Cohen
  over `L[a]` (ccc keeps `ℝ ∩ L[a][x]` countable). Then
  `y ∉ L[a, x] ⊇ f(x)` and `x ∉ L[a, y] ⊇ f(y)`, a contradiction.

The converse is Proposition 2 relativised to `a`. ∎ **[paper; the
ingredients are classical]**

This contains the boldface half of Theorem 3, and it applies to *every*
`Σ¹₂` function, not just the naming function `f_2`. In naming terms: **at
level 2, the only way to defeat the darts is to live inside `L[a]`.**

**Where the proof stops.** The proof uses one property of the class:
*absorption*. Every countable set in the class with parameter `x` lies in
an inner model `K(x)`, and two reals that are mutually Cohen over `K(∅)`
do not absorb each other. `Σ¹₂` has this property with `K(x) = L[a, x]`.
It fails at the next level:

- at `Π¹₂`, the singleton `{0#}` is a countable `Π¹₂` set outside `L`;
- at `OD`, Kanovei and Lyubetsky built a countable `OD` (indeed `Π¹₂`)
  set of reals with no `OD` element. **[classical; not reread]**

A countable value `f(x)` whose elements cannot be named from `x` is
exactly the room a counterexample to Q would need. Theorem 9 shows where
such room *cannot* come from.

**Theorem 9 (homogeneous products kill `OD(ℝ)` counterexamples).** Let
`M ⊨ ZFC` and let `G` be generic over `M` for either the finite-support
product of `κ ≥ ω₁` Cohen forcings or the measure algebra on `2^{κ×ω}`.
In `M[G]`, AX holds for every `f` that is `OD` from a real.

*Proof.* As for Theorem 5, with `M` in place of `L`. For random reals the
deciding condition is a Borel set `B` of positive measure coded in
`M[G↾(A ∪ {β})]`. By genericity, `ℵ₁` fresh coordinates `γ'` have
`r_{γ'} ∈ B`. Measure algebras are weakly homogeneous, and they factor
over sub-products. ∎ **[paper]**

If `M ⊨ CH` and `κ = ω₁`, then `M[G] ⊨ CH`. So any model where Q fails
must come from a forcing *without* this homogeneity. That points at the
same technology used for Jensen's real, the Sacks iteration
(`CH-AS-COMPRESSION.md`'s `W_S`) and Kanovei–Lyubetsky, all of which are
already on the table in this project.

**A quick test of `W_S`** (the countable-support Sacks iteration of length
`ω₁` over `L`). Its constructibility degrees are linearly ordered, which
was recalled from Groszek and not reread. That is the strongest form of
comparability one could hope for. Even so, any counterexample with
`f(x) ⊆ L[x]` fails there. If `y` has degree `α`, the `ℵ₁` reals of lower
degree do not construct `y`, so all of them must lie in the countable
set `f(y)`. So a counterexample in `W_S`, if one exists, must have values
outside `L[x]`, and it is not of level `Σ¹₂` (Theorem 8 agrees, since
`W_S` is not `L[a]` for a single real `a`). **[paper]**

**Next attack (now sharper; carried out in §8b, which corrects the
formulation below).** Move up one level, to `Π¹₂` graphs, the
first class without absorption.

> Does a `Π¹₂(a)` Freiling counterexample force `ℝ ⊆ L[b]` for some `b`
> that is `Δ¹₃(a)`?

`L[0#]` passes this test trivially (`b = 0#`). The real test is the
Kanovei–Lyubetsky model. Take their countable `Π¹₂` set `X` with no `OD`
element, and try to spread it into an `ω₁`-sequence of such sets that
covers the reals. If that works, the model has a `Π¹₂`-ish cover (an
answer to Q1 there) and probably no projective well-order. That would
refute Q2 at the first level where it can fail, and make the Freiling
cost strictly finer than well-orderability. If it fails, the reason
should be an absorption theorem for `Π¹₂`, which would push Theorem 8 up
one level.

## 8b. Third pass: trees settle the "yes" direction wherever they exist

Added 2026-11-29. Outcome: **Theorem 8's proof needs only a tree
representation, not `Σ¹₂`.** Whenever the graph of an anti-dart function is
the projection of a tree on ordinals, every real is constructible from that
tree. With sharps this covers `Π¹₂` and `Σ¹₃`. It also shows that the
target in §8a ("`ℝ ⊆ L[b]` for a real `b`") was too strong.

**Theorem 10 (Suslin counterexamples give well-orders).** Let `f` be a
counterexample to AX whose graph is `p[T]` for a tree `T` on
`ω × ω × κ` (`κ` an ordinal). Then `ℝ ⊆ L[T]`. In particular, if `T` is
`OD(a)`, the canonical well-order of `L[T]` is an `OD(a)` well-order of the
reals.

*Proof.* The section `f(x)` is `p[T(x)]`, where `T(x)` is a tree on
`ω × κ` and lies in `L[T, x]`. By Mansfield's perfect set theorem for trees,
if `p[S]` has an element outside `L[S]` then it contains a perfect set.
**[classical; Mansfield 1970, Jech Thm 25.23]** `f(x)` is countable, so
`f(x) ⊆ L[T, x]`. Now repeat Theorem 8 with `L[T]` in place of `L[a]`.
Suppose some `y ∉ L[T]`.

- If `ℝ ∩ L[T]` is uncountable, pick `x ∈ L[T] \ f(y)`. Then
  `f(x) ⊆ L[T, x] = L[T] ∌ y`, so the pair `(x, y)` wins.
- If `ℝ ∩ L[T]` is countable, take `x`, `y` mutually Cohen over `L[T]`.
  This is possible because `ω₁^{L[T]}` is countable and Cohen forcing is
  ccc. Then neither is in the other's model, so neither is in the other's
  `f`-set.

Both cases contradict the choice of `f`. ∎ **[paper; ingredients
classical]**

**Corollary 11.**

1. (ZFC) For `Σ¹₂(a)` graphs, the Shoenfield tree is in `L[a]`, so this is
   Theorem 8 again.
2. (Every real has a sharp.) For `Σ¹₃(a)` graphs, and so for `Π¹₂(a)`
   graphs, the Martin–Solovay tree is `OD(a)`. **[classical]** So a
   `Σ¹₃(a)` anti-dart function gives an `OD(a)` well-order of the reals.
   Q holds at the third level, up to "`OD`" in place of a projective bound.
3. More generally, the "yes" direction of Q holds for every anti-dart
   function whose graph has an `OD(a)` Suslin representation.

**Correction to §8a's target.** In `L[U]` (a measurable cardinal), CH
holds, every real has a sharp, and Silver's good `Σ¹₃` well-order gives a
`Σ¹₃` anti-dart function. **[classical]** But no single real `b` has
`ℝ ⊆ L[b]`, because `b#` exists and is not in `L[b]`. So the right
conclusion is "`ℝ ⊆ L[T]` for a canonical tree `T`", not "`ℝ ⊆ L[b]`".
In naming terms: the reals are not named from a single real, they are
named from the canonical tree.

**Where a "no" can still live.** A counterexample to Q must be an
anti-dart function with **no `OD(ℝ)` tree representation**. At the third
level that forces a universe where some real has no sharp. There are two
regimes:

- *Over `L` with no sharps* (Kanovei–Lyubetsky, Jensen-type products).
  `Σ¹₃` sets need not be Suslin via an `OD` tree there, and countable
  `Π¹₂` sets can have no `OD` elements. This is the only place left to
  look at the third level.
- *Beyond projective.* Under large cardinals there is no projective
  counterexample at all (Theorem 4). With CH and a measurable, the
  `OD(ℝ)` functions outside `L(ℝ)`'s Suslin sets are the open territory.

**Next attack (superseded by §8c: the description of the model below is
wrong).** In the Kanovei–Lyubetsky model `W` (a product of
`E₀`-saturated Jensen forcings over `L`, with countable `OD` classes `K_ξ`
that have no `OD` elements), there are two obvious candidate covers:

- `ℝ ∩ L[a'↾A]`, where `a'` runs over choices of representatives `a'_ξ ∈ K_ξ`;
- `ℝ ∩ L_α[a'↾α]`, the same thing for initial segments.

Neither works. Changing each representative by finitely many bits can
encode an arbitrary real, so `ℝ ∩ L[a'↾ω]` already sweeps out all of `ℝ`
as `a'` varies. That kills both candidates. A cover has to use finitely
many classes at a time:
`C_α = ⋃{ℝ ∩ L_α[a'_{ξ₁}, …, a'_{ξ_n}] : ξ_i < α, a'_{ξ_i} ∈ K_{ξ_i}}`.
This is countable and `OD`. Its union is the set of reals that depend on
finitely many coordinates. The concrete question is now:

> In `W`, is every real constructible from finitely many generics `a_ξ`?

If yes, `⟨C_α⟩` is an `OD` cover by countable sets, so `W` has an `OD`
anti-dart function. If `W` also has no `OD(ℝ)` well-order of the reals
(expected, since the `K_ξ` have no `OD` elements), Q fails there. If no,
then the reals that depend on infinitely many coordinates are what block a
cover, and the symmetry argument of Theorem 5 should apply to them. Either
answer settles Q for this model. The finite-dependence property is a
statement about the product forcing, and it can be checked from
Kanovei–Lyubetsky's construction.

## 8c. Fourth pass: the Kanovei–Lyubetsky model is not a test case, and products never are

Added 2026-11-29 after reading Kanovei–Lyubetsky, arXiv:1408.3901
(**[checked]** for the items below).

**Correction to §8b.** Their model adds `ω` copies of Jensen's
minimal-`Π¹₂`-singleton forcing `P` over `L`, with finite support. The
generics `{x_k : k < ω}` form a countable `Π¹₂` set with no `OD` elements
(their Thm 1.1; Lemma 7.4 says no other real in `L[G]` is `P`-generic; Lemma
7.5 says no `x_k` is `OD`). It is not an `ω₁`-product of distinct forcings
with `E₀`-classes, which is what §8b assumed. (The `E₀`-class version is a
separate paper, arXiv:1408.6642.) So `L[G] = L[b]` for the single real
`b = ⊕_k x_k`, and Theorem 8 applies with parameter `b`. **The real-parameter
form of Q holds there trivially.** The parameter-free form is a different
question. That model has no `OD` well-order of the reals, since the `x_k` are
not `OD`. Whether it has a parameter-free `OD` anti-dart function is open
here; see the remark at the end of this section. Their companion paper
arXiv:1609.01032 proves that after one Cohen, random, dominating or Sacks
real, every countable `OD` set of reals is in the ground model.
**[checked: statement only]**

**Theorem 12 (products of copies never refute Q).** Let `M ⊨ ZFC`, let `P ∈ M`
be any forcing that adds a real `ẋ`, and let `G` be generic over `M` for the
finite-support or countable-support product of `κ ≥ ω₁` copies of `P`. Assume
every real of `M[G]` lies in `M[G↾A]` for some countable `A`. (This holds if
the product is ccc or proper.) Then in `M[G]`, AX holds for every `f` that
is `OD` from a real.

*Proof.* Let `f` be `OD` from `a`, with `a ∈ M[G↾A]` and its name supported
on `A`. Fix `β ∉ A`, and write `x_γ` for the `γ`-th generic real. Suppose
`x_γ ∈ f(x_β)` for some `γ ∉ A ∪ {β}`. Some `p ∈ G` forces this. For a fresh
coordinate `γ'` outside `A ∪ {β} ∪ supp(p)`, let `ρ` swap `γ` and `γ'`. Then
`ρ` fixes the names of `a` and `x_β`, and it fixes the definition of `f`,
because `f` is `OD` from `a`. So `ρ(p)` forces `x_{γ'} ∈ f(x_β)`. Now
`ρ(p) ∈ G` exactly when `G(γ') ≤ p(γ)`, since the rest of `ρ(p)` is part of
`p`. By density, for every countable set `C` there is such a `γ' ∉ C`. That
gives uncountably many distinct `x_{γ'}` in the countable set `f(x_β)`, a
contradiction. So `x_γ ∉ f(x_β)` for every fresh `γ`. By the same argument
with `γ` fixed, every coordinate `β'` fresh for `A ∪ {γ}` (including `β`)
has `x_{β'} ∉ f(x_γ)`. So `(x_β, x_γ)` wins. ∎ **[paper]**

No homogeneity of `P` is used. Permuting coordinates does the work, and
Theorem 5 is the special case `P` = Cohen. With `M = L` and `κ = ω₁`, CH
holds for the finite-support product of Jensen forcing (ccc, since its finite
powers are ccc: their Cor. 6.5) and for the countable-support Sacks product.
So in both, CH holds and the darts beat every function `OD` from a real.

**Consequence.** A universe where the real-parameter form of Q fails would
have to satisfy all of the following:

- CH;
- no real `b` with `ℝ ⊆ L[b]` (Theorem 8);
- no `OD(ℝ)` tree representing the anti-dart function, so some real has no
  sharp (Theorem 10);
- not a product of `ω₁` copies of one forcing (Theorem 12), nor a
  homogeneous product (Theorem 9).

So it has to come from an **iteration**, or from a product of genuinely
*different* forcings. The Sacks iteration `W_S = L^{S_{ω₁}}` meets every
item on the list. Its constructibility degrees are linearly ordered (recalled
from Groszek, not reread), and that is exactly the kind of non-symmetric
comparability an anti-dart function feeds on. `CH-AS-COMPRESSION.md` (PR #54)
is already studying `W_S` for a different question.

**Next attack.** In `W_S`, by §8a any anti-dart function must have values
outside `L[x]`. Two concrete sub-steps:

1. *Rule it out by an iteration version of Theorem 12.* Sacks iterations have
   automorphisms only stage by stage. Try to show that a single condition
   deciding "`y ∈ f(x)`" can be copied to `ℵ₁` later stages, using the fact
   that `S_{ω₁}` restricted above a stage is again a Sacks iteration over
   the intermediate model.
2. *Or build one.* Use the linear order of degrees. Compare reals by degree
   and, within a degree `α`, by a canonical order. The obstacle is that each
   degree has `ℵ₁` reals, so within a degree one needs an `OD` ordering whose
   initial segments are countable. That is a question about one Sacks real
   over `L[s↾α]`.

Step 2 reduces to a one-real question that can be tested on its own. In
`L[s]` (one Sacks real over `L`), is there an `OD(s)` ordering of the reals of
degree exactly `s` in which each real has only countably many predecessors?
With parameter `s` the answer is yes, by the good `Σ¹₂(s)` well-order of `L[s]`.
The real question is whether this can be done *uniformly in `α`*, with no
parameter beyond the stage. That is what to test next.

**Remark on the parameter-free form in the Kanovei–Lyubetsky model.** The
permutation argument of Theorem 12 does not apply there directly, because
there are only `ω` coordinates. I tried running it over the `ℵ₁` reals
`⊕_n x_{σ(n)}` for `σ ∈ Sym(ω) ∩ L`. It breaks because the support of the
deciding condition depends on the pair. I have not settled this.

## 8d. Fifth pass: Q in the Sacks iteration reduces to one absorption lemma

Added 2026-11-29. Outcome: one general theorem says when anti-dart functions
cannot exist. Applied to the Sacks iteration, it reduces Q there to an
iteration version of a 2016 Kanovei–Lyubetsky theorem. I could not find that
version in the literature.

**Theorem 13 (absorption over an inner model).** Let `f` be `OD(a)`. Suppose
there is an inner model `N` with:

1. `a ∈ N`;
2. `ℝ ∩ N` uncountable;
3. `ℝ ⊄ N`;
4. *countable-`OD` absorption*: every countable set of reals that is `OD(p)`
   in `V`, with `p ∈ N`, belongs to `N`.

Then `f` is not a counterexample to AX.

*Proof.* Fix `y ∉ N`. For each `x ∈ ℝ ∩ N`, `f(x)` is countable and
`OD(a, x)` with `a, x ∈ N`, so `f(x) ∈ N` by (4). Hence `f(x) ⊆ N` and
`y ∉ f(x)`. If `f` were a counterexample, every such `x` would lie in
`f(y)`. Then `f(y) ⊇ ℝ ∩ N` would be uncountable. ∎ **[paper; elementary]**

This is the abstract form of case 1 in Theorems 8 and 10, where Mansfield
supplied (4) for the relevant class instead of for all `OD` sets. It also
says what a universe refuting Q must look like: for every inner model `N`
holding the parameter, with uncountably many reals but not all of them, some
countable `OD` set escapes `N`.

**Known instances of (4).** Kanovei and Lyubetsky (arXiv:1609.01032, Thm 1.1)
prove (4) with `N = V` for `V[a]`, where `a` is a single Cohen, random,
dominating or Sacks real. Their statement is for `OD` without parameters, and
the proof carries an ordinal parameter. Extending it to parameters
`p ∈ V` is **[expected]** but not checked. Their papers raise it only for
single homogeneous extensions, and neither mentions iterations.
**[checked: statements and remarks]** Example: in `L[s]` for one Sacks real,
Theorem 13 with `N = L` rules out every anti-dart function `OD` from a
constructible parameter. With the parameter `s` there is one (Theorem 8),
which is consistent because `s ∉ N`.

**Application to `W_S`** (countable-support Sacks iteration of length `ω₁`
over `L`). Every real of `W_S` lies in some `L[s↾α]`, and `ℝ ∩ L[s↾α]` is
uncountable but not all of `ℝ`. So Theorem 13 gives:

> **Corollary 14 (conditional).** Assume **Lemma S\***: for every `α < ω₁`,
> every countable set of reals that is `OD(p)` in `W_S` with
> `p ∈ L[s↾α]` belongs to `L[s↾α]`. Then `W_S` has no anti-dart function
> `OD` from a real. So `W_S` satisfies CH, has no single real that
> constructs all the reals, and still satisfies Freiling's axiom for every
> function definable from a real.

This needs no degree theory. Note that the remark in §8a about degrees in
`W_S` is not used here. If Lemma S\* holds, `W_S` does not refute Q.
Together with Theorems 9 and 12, the natural candidate models then all fail
to refute it. That would support the conjecture that **Q is true: a
definable anti-dart function always comes with a definable list of the
reals.** If Lemma S\* fails, the failure is a countable `OD` set that escapes
an initial segment of the iteration. That is exactly the raw material
Theorem 13 says a counterexample to Q would need.

**Next attack: prove Lemma S\*.** Plan:

1. Re-read the Sacks case of 1609.01032 (§6 onward, not yet read) and
   isolate what it uses about one Sacks real. It is presumably fusion plus
   the fact that a countable set of reals is decided on a perfect subtree.
2. Lift it to the iteration with the standard countable-support fusion for
   `S_{ω₁}`. A countable `OD(p)` set `X` lies in some `L[s↾γ]`. Show by
   induction on `γ ≥ α` that `X ∈ L[s↾α]`. The successor step is the
   one-real theorem over `L[s↾η]`, but with the tail of the iteration
   present. The difficulty is that the tail is not homogeneous, so
   "`OD` in `W_S`" is not "`OD` in `L[s↾(η+1)]`". The tail over
   `L[s↾(η+1)]` is again a Sacks iteration. So the step needs a version of
   the one-real theorem in which the extension `V[a]` is followed by a
   further Sacks iteration.

Either outcome is a theorem: a proof settles Q for the whole Sacks family,
and a failure gives the first model where Q could break.

## 8e. Sixth pass: Lemma S\* from two lemmas about the Sacks iteration

Added 2026-11-29. The Sacks section of arXiv:1609.01032 was not in the text I
could retrieve, so the one-real case below is my own reconstruction.
Outcome:

- the one-real case is proved here, with ground-model parameters;
- Lemma S\* for the iteration follows from two lemmas, R and H.

R and H are the same two lemmas that `CH-AS-COMPRESSION.md` (PR #54,
Proposition 14) depends on.

**Proposition 15 (one Sacks real, with parameters).** Let `s` be Sacks over
`V`. In `V[s]`, every countable set of reals that is `OD(p)` with `p ∈ V`
belongs to `V`.

*Proof.* Let `X = {w : φ(w, p)}` in `V[s]` be countable, and suppose
`z ∈ X \ V`. By Sacks minimality and continuous reading of names, there is
`q ∈ G` and a continuous `F ∈ V`, injective on `[q]`, with `z = F(s)`.
**[classical]** Strengthen `q` so that `q ⊩ φ(F(ṡ), p̌)`. For `S ⊆ ω` in
`V`, let `h_S` be the homeomorphism of `[q]` that swaps the two branches
at the `k`-th splitting level for each `k ∈ S`. Then `h_S ∈ V` maps `[q]`
onto itself, and `h_S(x) ≠ h_{S'}(x)` for every `x` when `S ≠ S'`. So
`s_S = h_S(s)` is Sacks over `V` and lies in `[q]`, and `V[s_S] = V[s]`.
Since `q` is in its generic filter, `V[s] = V[s_S] ⊨ φ(F(s_S), p)`. So the
reals `F(s_S)` are distinct elements of `X`, one for each of uncountably
many `S`. ∎ **[paper]**

The proof uses two things: the new generic gives *the same model*, and the
parameters come from `V`.

So Theorem 13 applies in `L[s]` with `N = L`. Every anti-dart function `OD`
from a constructible real fails there.

**Lifting to `W_S`.** Fix `N = L[s↾α]`. Suppose `X` is countable, `OD(p)` in
`W_S` with `p ∈ N`, and `z ∈ X \ N`. Two lemmas are needed.

- **R (degrees).** `N[z] = N[s↾[α, λ)]` for some `λ < ω₁`. This is the
  Groszek-type degree structure of the Sacks iteration, recalled and
  not reread. PR #54 uses the same statement.
- **H (homogeneity below determined conditions).** For countable `ρ`, below
  a determined condition `r`, `S_ρ` (over `N`) is isomorphic to all of
  `S_ρ`. The isomorphism `π` is in `N` and acts fibre by fibre in the order
  of the coordinates. This is PR #54's Lemma H, marked "to check" there.

We also use **Flip**, which is standard but not written out. A homeomorphism
`h_S` of `2^ω` at the first coordinate lifts to an automorphism `e_S` of
`S_ρ` that fixes `1`. It does so because each later iterand is "Sacks
forcing of the current model", and `N[h_S(s_α)] = N[s_α]`.

**Proposition 16 (conditional).** R, H and Flip imply Lemma S\*. Hence, by
Corollary 14, they imply that `W_S` has no anti-dart function `OD` from a
real.

*Proof.* Choose `γ < ω₁` beyond `λ` and beyond the supports of the relevant
names. By R, `G↾[α, λ) = Θ(z)` for a definition `Θ` with parameters in `N`.
Pick a determined `r ∈ G↾[α, γ)` that forces both `τ ∈ Ẋ` and
`Θ(τ) = Ġ↾[α, λ)`, where `τ` is a name for `z`. Put
`e = π⁻¹ e_S π` (H plus Flip). Then `e` is an automorphism of `S_ρ` below
`r` that lies in `N`, so `G' = e[G↾[α, γ)]` contains `r` and has
`N[G'] = N[G↾[α, γ)]`. The tail `G↾[γ, ω₁)` is still generic over this
same model for the same poset, because the iterands depend only on the
model. So `G' * G↾[γ, ω₁)` is generic over `N`, produces `W_S` again, and
contains `r`. Hence `τ[G'] ∈ X` and `Θ(τ[G']) = G'↾[α, λ)`. `π` acts
coordinate by coordinate, so distinct `S` give distinct `G'↾[α, λ)` and
therefore distinct `τ[G']`. There are uncountably many `S ∈ N`, so `X` is
uncountable. ∎ **[paper, conditional on R and H; Flip expected]**

**Where this leaves Q.** If R and H hold, the Sacks iteration joins the
homogeneous products (Theorem 9) and the products of copies (Theorem 12).
CH holds there and no single real constructs all the reals, yet every
anti-dart function definable from a real fails. Every natural CH model
without a definable list of the reals then satisfies "Freiling for
nameable functions". That is evidence for the conjecture **Q: an anti-dart
function definable from a real always comes with a definable list of the
reals.**

**Next attack.**

1. Prove H. PR #54 needs it too, so one proof serves both notes. The
   construction composes the one-real homeomorphisms `[T] ≅ 2^ω` fibre by
   fibre, using fusion to choose them continuously.
2. Check R against Groszek (1988) or Kanovei's treatment of degrees in
   Sacks iterations.
3. Then attack Q directly. Every model tested so far fails to refute it
   for one reason: some inner model absorbs countable definable sets
   (Theorem 13). The conjecture to try is that every CH universe has such
   an inner model `N` unless the reals have a definable list. A proof
   would settle Q, and a failure would show what a "no" model looks like.

## 8f. Seventh pass: Lemma H via Kanovei's perfect-set presentation

Added 2026-11-29. **Outcome.** H is a theorem of Kanovei's, once the
iteration is presented by perfect sets. R is a published fact (Schilhan).
Flip has a one-paragraph proof. So Lemma S\* and the Sacks case of Q now
depend on one classical link that I have not read: the equivalence between
that presentation and the usual countable-support iteration.

**The presentation.** Kanovei (arXiv:math/9508206; JSL 1999) iterates
Sacks forcing over an index set `ζ` using sets `X ⊆ D^ζ`, where `D = 2^ω`.
The conditions are the sets in `Perf_ζ`, which satisfy:

- P-1: `X` is closed and nonempty;
- P-2: every fibre `D_{Xz}(i)` is perfect;
- P-3: the projection condition for open sets;
- P-4: gluing;
- for well-founded `ζ`, every such set is automatically "shrinkable".

**[checked: definitions and §2 remark]** The generic object is a point
`g ∈ D^ζ`. Kanovei's Theorem 1 gives that `g(i)` is Sacks over
`M[g↾i]` **[checked]**. That `P_ξ` for an ordinal `ξ` is the usual
countable-support Sacks iteration, and that `M[G] = M[g]`, are stated in his
§7, which I have only in summary. **[classical; not reread]** This is the
one unread link.

**Lemma H (Kanovei, Thm 17).** For `X, Y ∈ Perf_ζ` there is a homeomorphism
`F : X → Y` such that

1. `x↾ξ = y↾ξ ⟺ F(x)↾ξ = F(y)↾ξ` for each initial segment `ξ ⊆ ζ`;
2. if `X↾ξ = Y↾ξ` then `F(x)↾ξ = x↾ξ`;
3. `X' ∈ Perf_ζ ⟺ F″X' ∈ Perf_ζ`.

**[checked: statement]** `D^ζ` itself is in `Perf_ζ`, so taking `Y = D^ζ`
gives, for each condition `X`, an isomorphism (by 3) between the cone below
`X` and the whole forcing. It lies in the ground model and keeps
projections (by 1). That is H exactly. It also answers PR #54's
"Lemma H, to check".

**Flip at any coordinate (proved here).** Fix `β < ζ` and a homeomorphism
`h` of `D` in the ground model. Let `Fl(x)` be `x` with `x(β)` replaced by
`h(x(β))`. Then `Fl` maps `Perf_ζ` onto itself:

- P-1 holds because `Fl` is a homeomorphism;
- for `i < β` the fibres are unchanged;
- the fibre at `β` becomes `h″(fibre)`, which is perfect;
- for `i > β`, the fibre above `Fl(z)` equals the fibre above `z`;
- P-3 and P-4 survive because `Fl` commutes with every projection to a
  set of coordinates containing `β` or avoiding it.

`Fl` fixes the top condition `D^ζ`. ∎ **[paper]** Taking
`h = h_S` (swapping at the splitting levels in `S`) gives `ℵ₁` many
automorphisms that pairwise disagree at coordinate `β` on every point.

**R, corrected (Schilhan, arXiv:2506.15308, Fact 2.4).** This fact was
checked against the text in PR #54 §7c. Over the ground model, the degrees
of reals in a countable-support Sacks iteration are exactly `[s̄↾C_γ]`.
Here `C_γ = {γ}` at successors, and at limits `C_γ` is a countable cofinal
subset of `γ`. **[checked by PR #54]** So the form of R in §8e
("`N[z] = N[s̄↾[α, λ)]`") becomes `N[z] = N[s̄↾C]` for some countable
`C ⊆ [α, ω₁)`.

**Proposition 16, updated.** In the proof, flip at `β₀ = min C` instead of
at the first coordinate. Let `F : r → D^ρ` be the Theorem 17 map and put
`e_S = F⁻¹ ∘ Fl_S ∘ F`. Then:

- by (1), `e_S(g)↾β₀ = g↾β₀`;
- the coordinate `e_S(g)(β₀)` takes different values for different `S`;
- so the values of `s̄↾C` under `e_S(g)` are pairwise distinct. `r` forces
  `Θ(τ) = s̄↾C`, so the reals `τ[e_S(g)]` are pairwise distinct as well.

The rest of the proof is unchanged. The tail beyond `γ` stays generic
because the iterands are "Sacks of the current model" and
`N[e_S(g)] = N[g]`.

**Status.**

- *Lemma S\** holds, given only the unread equivalence of Kanovei's
  `Perf_ξ` with the usual iteration and `M[G] = M[g]`. **[paper; one
  classical link not reread]**
- *Corollary.* The Sacks iteration `W_S` satisfies CH. No single real
  constructs all the reals there, and no anti-dart function is `OD` from a
  real.
- The four natural test families now all fail to refute Q:
  - homogeneous products (Theorem 9);
  - products of copies (Theorem 12);
  - one Sacks real (Proposition 15);
  - the Sacks iteration (this section).

**Next attack: the general conjecture.** *If the reals have no well-order
`OD` from `a`, then some inner model `N ∋ a` satisfies conditions (2)–(4)
of Theorem 13.* That conjecture would prove Q outright. The natural
candidate is `N = HOD_{a, x}`, for `x` far enough up, with `ℝ ⊄ N`
because there is no `OD(a)` well-order. Condition (4) for `HOD` is
"countable `OD(p)` sets of reals consist of `OD(p)` reals", and
Kanovei–Lyubetsky's `Π¹₂` example (§8c) shows it can fail with `p = ∅`.
So the first test is whether the failure persists for every real
parameter `p` in their model, where Theorem 8 already gives `ℝ ⊆ L[b]`.
If (4) holds there for `p = b`, that supports the conjecture. If not, it
points at a genuine `ℵ₁`-like `OD` ordering.

## 8g. Eighth pass: the general case reduces to one shape of degree order

Added 2026-11-29. Outcome: assume one property that holds in every model
tested so far. Then the only way Q can fail is through an ill-founded order
of "definability degrees". This section is my own argument and has not been
independently checked.

**Notation.** For a real `b`, let `CODE(b)` say: *every countable set of
reals that is `OD(b)` consists of `OD(b)` reals.* Kanovei–Lyubetsky's model
(§8c) is a model where `CODE(∅)` fails. Their arXiv:1609.01032 gives
`CODE(∅)` after one Cohen, random, dominating or Sacks real.
Propositions 15–16 give the parameter versions used here.

Write `y ⪯_a x` iff `y` is `OD(a, x)`. This is an `OD(a)` preorder.
Its initial segments are `I_a(x) = ℝ ∩ OD(a, x)`.

**Theorem 17 (reduction).** Suppose `CODE(b)` holds for every real `b`, and
let `f` be an anti-dart function that is `OD(a)`. Then one of the following
holds.

1. Some real `b` has `ℝ ⊆ OD(b)`. Then there is an `OD(b)` well-order of
   the reals, so Q holds.
2. For every real `x`, `I_a(x)` is countable, `⪯_a` is total, and `⪯_a` is
   **ill-founded**. Its well-founded part `W` is a countable set of
   `OD(a)` reals, and above `W` there is no least degree. (Lemma 22 in
   §8j shows that `W` is exactly the bottom degree `ℝ ∩ OD(a)`.)

*Proof.*

- *Each `HOD_{a,x}` either contains all reals or only countably many.* Fix
  `x`, and apply Theorem 13 with `N = HOD_{a,x}`. Condition (4) holds,
  because a countable set that is `OD(p)` with `p ∈ N` is `OD(a, x)`, so
  `CODE(a ⊕ x)` puts its elements in `N`. So either `ℝ ⊆ OD(a, x)`
  (case 1), or `ℝ ∩ OD(a, x)` is countable.
- *Totality.* Assume we are not in case 1, so every `I_a(x)` is countable.
  `CODE(a ⊕ x)` gives `f(x) ⊆ OD(a, x) = I_a(x)`. Since `f` is anti-dart,
  every pair is `⪯_a`-comparable, so `⪯_a` is an `ℵ₁`-like total preorder.
- *Ill-foundedness.* Suppose `⪯_a` were well-founded. Each rank level `L_ξ`
  is `OD(a)`, and it is countable because it lies inside `I_a(x)` for any
  `x ∈ L_ξ`. `CODE(a)` then makes every element of `L_ξ` an `OD(a)` real.
  So `ℝ ⊆ OD(a)`, which is case 1. The same argument shows that the
  well-founded part `W` consists of `OD(a)` reals and is countable. ∎
  **[paper]**

**What a "no" model must look like.** Suppose `CODE` holds for all
parameters. A model where Q fails then has an `OD(a)` total order on the
definability degrees. Every degree has only countably many reals below it,
and the order has an ill-founded tail of size `ℵ₁` with no minimal element.
I know of no model like that. Every model checked in §§8a–8f has either
`ℝ ⊆ OD(b)` for some `b` (`L[a]`, `L[U]`, Kanovei–Lyubetsky with `b`) or no
total comparability at all (the Cohen, random and Sacks families, by
Theorems 9, 12, 15 and 16).

**Next attack: rule out case 2.** Fix `x` above `W`. Two facts look
usable.

- *Cohen reals over `HOD_{a,x}` exist.* That model has countably many reals,
  so it has countably many dense sets of Cohen forcing. So the Cohen reals
  over `HOD_{a,x}` form a comeager set. By totality, `x ⪯_a y` for every such
  `y`, so `x ∈ HOD_{a,y}`.
- *Mutual genericity.* For mutually Cohen `y, y'` over `HOD_{a,x}`, totality
  puts one of them in the other's `HOD`. This contradicts the
  Kanovei–Lyubetsky intersection lemma `M[y] ∩ M[y'] = M` *if*
  `HOD_{a,y} = HOD_{a,x}[y]`.

So case 2 is ruled out if this Vopěnka-type identity holds for Cohen reals
over a countable-real `HOD`, at least for a comeager set of `y`. That
identity is the next thing to prove or refute. A proof would settle Q
under `CODE`. A failure would be a real lead towards a "no" model.

## 8h. Ninth pass: what case 2 of Theorem 17 would require

Added 2026-11-29. Outcome: a weaker statement than the Vopěnka-type identity
of §8g is enough to rule out case 2. Case 2 is also shown to need two
properties that pull against each other. That tension points to one
concrete kind of model to build or refute. Everything here is my own
argument, self-checked only.

**Proposition 18 (a single incomparable pair is enough).** Assume we are in
case 2 of Theorem 17. Then `ℝ ∩ HOD_a` is countable, so pairs `(x, y)` that
are mutually Cohen over `HOD_a` exist and form a comeager set. Case 2 is
ruled out as soon as one such pair has `y ∉ HOD_{a,x}` and `x ∉ HOD_{a,y}`.
Call this **Lemma V(a)**. ∎ (Totality fails for that pair.)

The identity `HOD_{a,y} = HOD_{a,x}[y]` from §8g implies Lemma V. Lemma V is
weaker, because it only needs one good pair.

**Proposition 19 (case 2 needs a definable set without the Baire
property).** Consider the relation `E = {(x, y) : y ∈ OD(a, x)}`, which is
`OD(a)`. In case 2:

- every vertical section of `E` is countable;
- every horizontal section of `E` is co-countable, by totality.

If `E` had the Baire property, Kuratowski–Ulam would make it both meager and
comeager. So `E` is an `OD(a)` set of pairs of reals without the Baire
property. ∎ **[paper; Kuratowski–Ulam classical]**

So a case-2 universe needs both of the following:

1. **Few definable reals everywhere.** `ℝ ∩ HOD_b` is countable for every
   `b`, so Cohen reals over every `HOD_b` exist. This is the kind of
   behaviour seen in Solovay's model, where every `OD(ℝ)` set has the Baire
   property.
2. **Total comparability of definability degrees.** That gives a
   definable set without the Baire property (Proposition 19).

In every model I know, (1) comes from collapsing cardinals, and collapses
add mutually Cohen reals that are *incomparable* (Theorems 5 and 9). Total
comparability comes from linear iterations like Sacks, and those keep
`ω₁^{L[x]} = ω₁`, which makes the degrees uncountable. Kanovei's
non-well-founded Sacks iterations (arXiv:math/9508206) do give *ill-founded*
total orders of degrees, indexed by any linear order `I`. But over `L` each
degree still has `ℵ₁` reals, so they fail (1).

**Next attack: an ill-founded iteration that also collapses.** The only
shape left is an iteration along an `ℵ₁`-like ill-founded order `I` in which:

- each step adds a real that is generic over the earlier ones (giving (1));
- each step *codes* all earlier generics into the new real definably
  (giving totality);
- and `CODE` survives.

There are two outcomes.

- *Build it.* Then Q fails, and the Freiling cost becomes a genuinely new
  invariant.
- *Refute it.* A natural route is to show that a step which both collapses
  and codes destroys `CODE`. The degree classes (countable, `OD` from the
  real one level up) would then contain no definable elements, like
  Kanovei–Lyubetsky's set. If that works, Q holds under the weaker
  assumption "`CODE` holds cofinally" rather than everywhere.

The first concrete step is the refutation route at a single step. Over a
ground with countably many reals, add a Cohen real `y` and force `x`
(below `y`) to become `OD(y)` by coding. Then check whether the class of
reals Turing-equivalent to `y` (a countable set `OD` from `y`'s degree)
picks up non-`OD` elements.

## 8i. Tenth pass: in case 2, every degree is a limit from above

Added 2026-11-29. Outcome: `CODE` plus totality force a rigid, self-similar
shape on the degree order. That shape is a precise target. Either some
forcing realises it, or the shape is contradictory. My own argument,
self-checked only.

Setting: case 2 of Theorem 17. `CODE(b)` holds for every real `b`. The
preorder `⪯ = ⪯_a` (definability from `a` together with the other real) is
total. Each `I(x) = ℝ ∩ OD(a, x)` is countable. Fix `x` and put
`M = HOD_{a,x}`.

**Proposition 20.**

1. **No countable definable set sits strictly above `x`.** Let
   `K ⊆ {z : x ≺ z}` be countable and `OD(a, x)`. Then `K = ∅`.
2. **No immediate successor.** The degree of `x` has no immediate
   successor. In particular there is no least degree above `x`.
3. **Cohen reals are coinitial.** Let `C` be the set of reals Cohen over
   `M`. It is comeager, it lies above `x`, and it has no least degree. Every
   real strictly above `x` has an element of `C` below it. The reals lying
   below all of `C` are exactly `I(x)`.
4. **Every degree is a limit from above.** There is a strictly descending
   sequence `y₀ ≻ y₁ ≻ …` of reals Cohen over `M` with
   `⋂_n I(y_n) = I(x)`.

*Proof.*

- *(1).* By `CODE(a ⊕ x)`, every element of `K` is `OD(a, x)`, so it lies
  in `I(x)`. But every element of `K` is strictly above `x`, so `K` is
  empty.
- *(2).* The reals of the immediate-successor degree would form a
  countable `OD(a, x)` set above `x`, contradicting (1).
- *(3).* `M` has countably many reals, so `C` is comeager. Its elements
  are not in `M`, so by totality they lie above `x`. Its least degree, if
  it had one, would be a countable `OD(a, x)` set above `x`. The cut
  `⋂_{y ∈ C} I(y)` is countable and `OD(a, x)`. It contains `I(x)`, and by
  `CODE` it is contained in `I(x)`. So for any `z ≻ x`, some `y ∈ C` has
  `y ≺ z`.
- *(4).* Fix `y ∈ C`. The countable set `I(y) ∩ C` has no least element by
  (3), and it is coinitial above `x`. Pick a descending sequence that is
  coinitial in it. ∎ **[paper]**

**The shape.** Above the countable well-founded part `W`, the degree order
is an `ℵ₁`-like total order in which every point is approached from above
by an `ω*`-sequence of degrees. Each of those degrees is Cohen-generic over
the point's `HOD`. Equivalently: `HOD_{a,x}` is the intersection of a
descending chain `HOD_{a,y₀} ⊇ HOD_{a,y₁} ⊇ …`, where each `HOD_{a,y_n}`
contains a Cohen real over `HOD_{a,x}`, and these Cohen reals become
definable from one another going *down*.

This is what a non-well-founded iteration along a dense-from-above order
would produce. The iteration runs along an `ℵ₁`-like linear order `I` in
which every point is a limit from above. Each step:

- adds a Cohen-over-the-past real;
- collapses, so that each stage has countably many reals;
- codes all later-indexed reals' predecessors definably.

Kanovei's non-well-founded Sacks iterations (§8h) run along arbitrary `I`,
but they neither collapse nor make the new reals Cohen.

**Next attack.** Two routes, both concrete.

1. *Contradiction from (1).* Statement (1) is very strong: definability
   from `x` alone can never single out any countable set above `x`. Look
   for an `OD(a, x)` operation that does produce one. A natural candidate
   is a canonical "least Cohen-over-`M` real in the ordinal-definable
   well-order of some `HOD_{a,x,ξ}`" for a countable ordinal `ξ`, which is
   again `OD(a, x)`. The question is whether `HOD_{a, x}` with a countable
   ordinal added can see a real above `x`. If it always can, case 2 is
   impossible and Q holds under `CODE`.
2. *Construction.* Otherwise, try to realise the shape with a
   Kanovei-style iteration along a dense `ℵ₁`-like order of "Cohen plus
   coding" steps. Then check (1) in it directly.

Route 1 is first. Ordinals are free parameters in `OD`, so `OD(a, x)`
already allows countable ordinals. The question is therefore whether
`HOD_{a,x}` has any real above `x` at all, and by definition it has none
(its reals are `I(x)`). So route 1 has to use the anti-dart function `f`
itself, not just `HOD`. The concrete sub-question is whether
`f(z)` for `z ∈ C` must meet `C`, and whether that can be turned into an
`OD(a, x)` countable set above `x`.

**Addendum: route 1 through `f` is empty.** In case 2, take `w ≻ z`. Then
`w ∉ I(z) ⊇ f(z)`, so the anti-dart property forces `z ∈ f(w)`. So `f(w)`
contains every real strictly below `w`, and `f(w) ⊆ I(w)`. In other words
`f` is `I` up to the degree of `w` itself, and it carries no information
beyond `⪯`. That gives a clean restatement.

> **Corollary 21.** Assume `CODE` for all parameters. Then Q fails if and only
> if some universe has a real `a` such that "`y` is `OD(a, x)`" is a total
> preorder of the reals with every `I(x)` countable. (Then `f = I` is an
> anti-dart function, and there is no `OD(b)` well-order of the reals for
> any `b`.)

So the darts question has become a question about definability degrees
alone. Can the degrees "ordinal-definable from `a` and `x`" form a total
order in which every real has only countably many reals below it? The
known examples fall into two groups:

- `L`, `L[a]` and `L[U]`: total, but every `I(x)` is all of `ℝ`;
- Cohen, random and Sacks-style models: `I(x)` small, but not total.

**Next attack (replaces route 1).** Try to show directly that a total
`⪯_a` with countable initial segments violates `CODE` somewhere. The
candidate witness is the countable set `I(y) ∩ C` from Proposition 20(4).
It is `OD(a, y)` with no least element. Test whether its elements must be
`OD(a, y)`. They are, trivially, since they lie in `I(y)`. So the
violation, if there is one, has to come from a set definable from a real
*between* the degrees. The next step is to examine sets of the form
`{z : x ≺ z ≺ y}`, which are `OD(a, x, y)` and countable. Each is closed
under the descending sequences of (4), and its elements are all
`OD(a, x ⊕ y)`. Find a parameter `b` for which such a set is `OD(b)` but
has an element that is not `OD(b)`.

## 8j. Eleventh pass: the bottom is the definable reals, and the inner models freeze

Added 2026-11-29. A literature search (2026-11-29) found nothing on universes
where ordinal-definability degrees of reals are linearly ordered with
countable initial segments. It turned up only the Kanovei–Lyubetsky papers
already used. My own arguments, self-checked only.

Setting: case 2, under `CODE`. `B = ℝ ∩ OD(a)` is countable.

**Lemma 22.**

1. **The well-founded part is just the bottom degree.** `W = B`, and `B`
   is the least degree. Above `B` there is no least degree.
2. **Definable ordinal invariants freeze.** Let `F : ℝ → Ord` be `OD(a)`.
   Then every fibre `F⁻¹(δ)` is either uncountable or contained in `B`. If
   `F` is also `⪯`-monotone, then `F` is constant on `ℝ \ B`.
3. **The inner models `HOD_{a,x}` look alike.** For `x ∉ B`, the
   following do not depend on `x`:
   - `ω₁^{HOD_{a,x}}`;
   - each `ℵ_n^{HOD_{a,x}}`;
   - `(2^{ℵ₀})^{HOD_{a,x}}` (from some point on).

   All of them are countable ordinals.

*Proof.*

- *(1).* If `z ∈ B`, then `z ∈ OD(a, x)` for every `x`, so `z` is below
  everything. Conversely, §8g showed `W ⊆ B`. By Proposition 20 at any
  `x ∈ B`, there is no least degree above `B`.
- *(2).* A fibre is `OD(a)`, using the ordinal `δ` as a parameter. A
  countable fibre consists of `OD(a)` reals by `CODE(a)`, so it lies in
  `B`. If `F` is monotone, its fibres are convex. In an `ℵ₁`-like order an
  uncountable convex set is a final segment, so only one fibre can be
  uncountable, and every other fibre lies in `B`.
- *(3).* `x ⪯ y` gives `HOD_{a,x} ⊆ HOD_{a,y}`.
  - Larger models have fewer cardinals, so each `ℵ_α` can only grow, and
    each is monotone. Apply (2).
  - For the continuum, once the relevant `ℵ`'s have stabilised, the
    larger model does not collapse `|I(x)|`. So the continuum is monotone
    too.
  - All of these are countable in `V`, because each model has countably
    many reals. ∎ **[paper]**

**Picture.** Above the countable set `B` of definable reals, the models
`HOD_{a,x}` form an `ℵ₁`-like, nowhere well-founded chain. All of them have
the same cardinals and the same countable continuum `κ*`, and their reals
strictly increase. By Vopěnka, every set of ordinals in `HOD_{a,y}` is
generic over `HOD_{a,x}` when `x ⪯ y`. So the chain is a chain of
cardinal-preserving generic extensions indexed by an ill-founded order, and
each `HOD_{a,x}` is the intersection of the models above it
(Proposition 20(4)).

**Next attack: a descending chain of generic extensions.** Proposition 20(4)
gives `HOD_{a,y₀} ⊇ HOD_{a,y₁} ⊇ …`. Each `HOD_{a,y_n}` is a generic
extension of `HOD_{a,x}` that preserves cardinals and adds a Cohen real.
Their reals intersect down to `I(x)`. Each `HOD_{a,y_{n+1}}` also lies
inside `HOD_{a,y_n}` as an intermediate model of a generic extension of
`HOD_{a,x}`. So the descending chain can be compared with the classical
theory of intermediate models (Grigorieff) and of decreasing sequences of
generic extensions (Sakarovitch, and the "tail models" literature). The
target (**withdrawn in §8k**: Cohen tail models satisfy it) was a theorem of this form: a descending ω-chain of intermediate
models of one generic extension, each adding a Cohen real, cannot have
intersection *exactly* the ground model *while every later model is
definable in the earlier one from a real*. The definability comes from
`HOD`. If that holds, case 2 is impossible, and Q is proved under `CODE`.

## 8k. Twelfth pass: descending chains do not kill case 2

Added 2026-11-29. **Outcome: negative for the route proposed in §8j.** The
local shape that Propositions 20 and 22 force is realised inside an ordinary
Cohen extension. So no theorem about descending chains of generic
extensions can rule out case 2 by itself. Any contradiction has to use the
global total order. My own argument, self-checked only.

**The local shape is consistent.** Let `c` be Cohen over `M`, viewed as
columns `c_k` that are mutually Cohen over `M`. Put `y_n = ⟨c_k : k ≥ n⟩`.
Then:

- `M[y₀] ⊇ M[y₁] ⊇ …`;
- each `y_n` is Cohen over `M`;
- each `y_{n+1}` is computable from `y_n`, but not conversely;
- `⋂_n M[y_n] = M`, because the tail model of a product of Cohen forcings is
  the ground model. This is recalled, not reread, and I tag it
  **[expected]**.

This is exactly the descending chain of Proposition 20(4), including the
clause "each later model is definable from a real in the earlier one". So
the target theorem stated in §8j is **false**, and I withdraw it.

**What the global order adds.** Fix `x` above `B`, let `M = HOD_{a,x}`, and
let `C` be the set of reals Cohen over `M`.

**Lemma 23 (coding is forced).** In case 2, for every pair `(y, y')`
mutually Cohen over `M`, either `HOD_{a,y} ⊋ M[y]` or `HOD_{a,y'} ⊋ M[y']`.
So the set `A = {y ∈ C : HOD_{a,y} = M[y]}` contains no mutually generic
pair. In particular `A` is not comeager. Hence on a non-meager set of
Cohen reals `y`, `HOD_{a,y}` contains a real that is not in `M[y]`.

*Proof.* By totality, say `y' ∈ OD(a, y)`. By mutual genericity
`y' ∉ M[y]`, so `HOD_{a,y} ≠ M[y]`. If `A` were comeager, then `A × A`
would be comeager, and so it would meet the comeager set of mutually
generic pairs. ∎ **[paper]**

So a case-2 universe has to *code* information into Cohen reals over every
`HOD_{a,x}`, on a non-meager set of them. In every model checked so far,
Cohen reals over the relevant inner model are "clean": `HOD_{a,y} = M[y]`,
by homogeneity (Theorems 5 and 9). Case 2 needs the opposite.

**Where this leaves the general question.** Two outcomes remain.

- *Q holds under `CODE`.* This would follow from Lemma V, which says some
  mutually Cohen pair over `HOD_a` is clean. Lemma 23 shows that this is
  exactly what has to fail in case 2.
- *A case-2 model exists.* That needs a forcing which makes non-meager many
  Cohen-over-`HOD` reals carry definable information about other Cohen
  reals, uniformly along an ill-founded `ℵ₁`-like order, while preserving
  `CODE`. This is a forcing-construction problem of the kind Kanovei and
  Lyubetsky solve with Jensen-type forcings. It is out of reach of the
  structural arguments here.

**Next attack.** The construction side is now the informative one. A first
test fits in one step. Over `L`, add `ω₁` Cohen reals and then a coding
forcing that makes `c_1 ∈ OD(c_0)` (for example, coding `c_0 ⊕ c_1` into the
`GCH` pattern above `ℵ_ω`, keyed to `c_0`). Then check two things:

1. Does `CODE(c_0)` survive?
2. Does `HOD_{c_0}` still have only countably many reals?

If both hold, coding is compatible with `CODE`, and the full ill-founded
construction becomes a real plan. If `CODE` fails, that is evidence that
coding always breaks `CODE`. Proving that in general would settle Q under
`CODE`.

## 8l. Thirteenth pass: the one-step coding test, and a Vopěnka reformulation

Added 2026-11-29. My own arguments, self-checked only.

**One-step coding test (the plan from §8k).** Over `L`, add `ℵ₁` Cohen
reals `c_α`. Put `w = c_0 ⊕_{XOR} c_1`, and code `w` into the `GCH` pattern
at `ℵ_{ω+n}` with an Easton product `P_w ∈ L[w]`. Call the result
`V = L[G][H]`.

- `P_w` is `ℵ_{ω+1}`-closed, so it adds no reals. `w` is `OD` in `V`, so
  `c_1 ∈ OD(c_0)` and `c_0 ∈ OD(c_1)`.
- Re-factor: `V = L[w][c_0][⟨c_α⟩_{α≥2}][H]`. Here `(w, c_0)` is again a
  mutually Cohen pair, and the rest is weakly homogeneous and defined in
  `L[w]`. So `HOD_{c_0} ∩ ℝ = ℝ ∩ L[w, c_0]`.
- **`CODE(c_0)` survives.** A countable `OD(c_0)` set lies in `L[w, c_0]`
  by the coordinate-swap argument of Theorem 12. A real depending on a
  minimal finite set of coordinates beyond `{0, 1}` has pairwise distinct
  swapped images, by the mutual-genericity intersection
  `L[F][c_γ] ∩ L[F][c_γ'] = L[F]`. The same holds for every real parameter.
  **[paper]**
- This model does not test case 2. `HOD_{c_0}` has `ℵ₁` reals, because
  nothing was collapsed. The coding is also *symmetric*: XOR coding puts
  each of the two reals in the other's `HOD`.

**What the test shows.** Coding keyed to an `OD` pattern (a `GCH` pattern,
or any set of ordinals) is always decoded inside `HOD_a[y]`. A
mutually-Cohen-over-`HOD_a` pair can never be coded that way, because
`y' ∉ HOD_a[y]`. So the coding that Lemma 23 requires cannot be ordinary
pattern coding. It would have to live in the part of `HOD_{a,y}` that goes
beyond `HOD_a[y]`.

**Vopěnka reformulation.** Let `𝔹` be the Vopěnka algebra of `OD(a)` sets
of reals, `H = HOD_a`, and `G_y = {b ∈ 𝔹 : y ∈ b}`.

**Lemma 24.** `HOD_{a,y} = H[G_y]`, and `G_y` is `𝔹`-generic over `H`.

*Proof.* The genericity is Vopěnka's theorem. **[classical; Jech 15.46,
statement checked via Goldberg–Hathaway Thm 2.7]**

- (⊇) `G_y` is `OD(a, y)`, and its elements are in `H`.
- (⊆) Let `X` be an `OD(a, y)` set of ordinals, `X = {ξ : φ(ξ, y)}`. Put
  `b_ξ = {z : φ(ξ, z)} ∈ 𝔹`. The sequence `⟨b_ξ⟩` is `OD(a)`, so it is in
  `H` via codes. Then `X = {ξ : b_ξ ∈ G_y} ∈ H[G_y]`.

Sets in `HOD_{a,y}` are coded by such `X`. ∎ **[paper; elementary]**

Note that this is `H[G_y]`, with the full Vopěnka filter, not `H[y]`. The
literature I checked (Friedman's HOD notes; Goldberg–Hathaway,
arXiv:2505.01393) states only that `y ∈ H[G_y]`, not that `G_y ∈ H[y]`.
**[checked]**

**Corollary 25 (case 2, restated).** In case 2, for all reals `y, y'`,
either `G_{y'} ∈ H[G_y]` or `G_y ∈ H[G_{y'}]` by Lemma 24 and totality.
Thus case 2 is impossible if there are reals `y, y'` both outside `H`
whose filters are product-generic over `H` for `𝔹 × 𝔹`.

*Proof.* For a product-generic pair, `H[G_y] ∩ H[G_{y'}] = H` by the
product forcing intersection argument. If one filter belonged to the
other extension, its real, recovered from the basic clopen cylinders in
that filter, would belong to both extensions and hence to `H`. This
contradicts the choice of the reals. ∎ **[paper; corrected after J3]**

The restriction to reals outside `H` is essential. For two distinct
`OD(a)` reals, their singletons are atoms of `𝔹`. The pair of principal
filters is product-generic because every dense subset contains the
corresponding pair of atoms. Both filters belong to `H`, so the pair is
compatible with totality.

Equivalently, the product route asks for a generic pair below the
`OD(a)` condition consisting of the non-`OD(a)` reals in each factor.
The restriction is atomless: a nonempty condition there cannot be a
singleton, and a basic clopen cylinder separates any two distinct
points of it. The existence of such a pair in the ambient universe
remains open here. A countability argument for the dense requirements
would also need to show that the sets of pairs meeting those requirements
are comeager.

The clean Cohen pair of Lemma V is a separate sufficient condition. If
`G_y ∈ H[y]` for comeager many reals Cohen over `H`, the Cohen argument
gives such a pair. Proposition 26 below proves that this cleanliness
condition fails in case 2.

**Status after the two passes promised in §8k.** Q is not settled under
`CODE`. Ordinary coding cannot realise case 2. The remaining question
about the full Vopěnka filter is whether it can carry more information
than its real, as measured by `G_y ∉ H[y]`.

## 8m. Fourteenth pass: coding is forced almost everywhere, and uniformly

Added 2026-11-29. My own arguments, self-checked only.

A literature search did not settle the Vopěnka question of Corollary 25
(whether `G_y ∈ HOD_a[y]`). I found no statement either way. This pass
instead shows how badly that equation must fail in case 2. Throughout, let
`H = HOD_a` and `I(y) = ℝ ∩ OD(a, y)`. In case 2, `ℝ ∩ H` and every `I(y)`
are countable (§8h, §8j).

**Proposition 26 (coding on a comeager set).** In case 2, the set

`T = {y : I(y) ⊆ H[y]}`

is meager. Equivalently, for comeager many reals `y`, some real that is
`OD(a, y)` lies outside `H[y]`. In particular, `G_y ∉ H[y]` for comeager
many `y`.

*Proof.* Suppose `T` is not meager.

1. `ℝ ∩ H` is countable, so the reals Cohen over `H` form a comeager set.
   Pick `x ∈ T` that is Cohen over `H`.
2. `ℝ ∩ H[x] ⊆ I(x)` is countable, so the reals Cohen over `H[x]` are
   comeager. Pick `y ∈ T` that is Cohen over `H[x]`.
3. Then `(x, y)` is Cohen × Cohen generic over `H`, so
   `H[x] ∩ H[y] = H`, and neither `x` nor `y` is in `H`.
4. By totality, `y ∈ I(x) ⊆ H[x]` or `x ∈ I(y) ⊆ H[y]`. Here we use
   `x, y ∈ T`. Either way, a real outside `H` lies in `H[x] ∩ H[y]`.
   This is a contradiction.

The last clause follows from Lemma 24: `I(y) ⊆ HOD_{a,y} = H[G_y]`. ∎
**[paper]**

This improves Lemma 23 in two ways. The bad set is now comeager rather than
merely non-meager. The argument also needs no Baire-property assumption on
`T`, because it picks the two points one after the other.

**Corollary 27 (a uniform coder).** In case 2, there is an `OD(a)` function
`F` defined on a comeager set with `F(y) ∈ I(y) \ H[y]`.

*Proof.* `H[y]` is a class definable from `a` and `y`. The canonical
well-order of `OD(a, y)` is uniform in `y`. Let `F(y)` be the least element
of `I(y) \ H[y]` in that order. ∎ **[paper]**

So a case-2 universe carries one definable map that sends almost every real
`y` to a real `F(y)`. This real is definable from `y` and lies outside
the model `H[y]` generated by `y`. In particular, `G_y ∉ H[y]` for
comeager many reals, ruling out the cleanliness condition for the
Cohen route in §8l.

**Remark (BP).** Let `R = {(x, y) : y ∈ OD(a, x)}`. Its vertical sections
`I(x)` are countable. The vertical sections of its transpose are
co-countable at most. If `R` had the Baire property, Kuratowski–Ulam would
make `R` and its transpose meager. Their union contains the comeager set of
mutually Cohen pairs, so this is impossible. Hence in case 2, `R` is an
`OD(a)` set without the Baire property. This is Proposition 19's set, now
named explicitly.

**Next attack: the fibres of `F`.** Each fibre `F^{-1}(z)` is `OD(a, z)`.
Two cases:

- *Some fibre is non-meager.* Then there are mutually Cohen `y, y'` with
  `F(y) = F(y') = z`. So `z ∈ HOD_{a,y} ∩ HOD_{a,y'}` but `z ∉ H[y]`.
  The goal is to turn this into a countable `OD(a, z)` set with no
  `OD(a, z)` element, which `CODE(z)` forbids. The candidate set is the
  countable set `I(y) ∩ I(y')`, taken uniformly over the fibre.
- *Every fibre is meager.* Then `F` is meager-to-one on a comeager set.
  The goal is a perfect-set argument: an `OD(a)` meager-to-one function
  cannot have all values `≺` its arguments when initial segments are
  countable.

Whichever case closes first decides whether Q holds under `CODE`. The
second case looks more tractable, since it is a statement about one `OD(a)`
function.

## 8n. Fifteenth pass (budget pass 1 of 3): the fibres of `F` lead back to Vopěnka

Added 2026-11-29. My own arguments, self-checked only. From here the
checklist is frozen to the items that decide Q under `CODE`, with a budget
of three passes (see `FREILING-Q-CHECKLIST.md`).

Notation: `M_z = HOD_{a,z}`.

**Proposition 28 (Proposition 26 relativised).** In case 2, for every real
`z`, the set `{y : I(y) ⊆ M_z[y]}` is meager.

*Proof.* Repeat the proof of Proposition 26 with `M_z` in place of `H`.

- Countability: `ℝ ∩ M_z = I(z)`. If `x` is Cohen over `M_z`, then
  `x ∉ I(z)`, so `z ∈ I(x)` by totality. Then `M_z[x] ⊆ HOD_{a,x}`, so
  `ℝ ∩ M_z[x] ⊆ I(x)`, which is countable.
- The rest is as before. Pick `x` Cohen over `M_z`, then `y` Cohen over
  `M_z[x]`, both in the set. Totality puts one of them in
  `M_z[x] ∩ M_z[y] = M_z`. That contradicts genericity. ∎ **[paper]**

**Consequences for the open list.**

1. *Item 2 is not a separate route.* "`HOD_{a,y} = HOD_{a,x}[y]` for
   comeager many Cohen `y`" is refuted by Proposition 28 in case 2. If it
   holds for even one `x`, case 2 fails. So item 2 is equivalent to the
   negation of case 2 and merges with the Vopěnka question.
2. *The fibre split of §8m does not bypass Vopěnka.*
   - Case A: some fibre `F^{-1}(z)` is non-meager. For `y` in that fibre
     and Cohen over `M_z`, `F(y) = z ∈ M_z[y]`. So `F(y)` is hidden from
     `H[y]` but not from `M_z[y]`. Proposition 28 then supplies a new
     hidden real `F_z(y) ∉ M_z[y]`. This is not a contradiction: it
     produces a sequence of coders, each hiding from a larger model.
   - Case B: all fibres are meager. The perfect-set argument I had in
     mind needs `F` restricted to a comeager set to be continuous (BP).
     The Remark after Corollary 27 shows that the relation `F` lives in
     lacks BP in case 2.

   So neither case closes with structural arguments. Both need the same
   missing input: that membership `y ∈ E`, for an `OD(a, z)` set `E`, is
   decided by forcing over `M_z[y]` for comeager many `y`. That is the
   Vopěnka question (Corollary 25) again.

**Where pass 1 leaves Q under `CODE`.** Everything reduces to one
question.

**Question V.** Can there be a universe, with `ℝ ∩ HOD_a` countable,
in which `HOD_{a,y} ⊋ HOD_a[y]` holds for comeager many reals `y`, and
indeed with `OD(a, y)` reals outside `HOD_{a,z}[y]` for every `z`?

A "no" proves Q under `CODE` (by Proposition 26). A "yes" does not refute
Q, but it is necessary for any counterexample.

**Pass 2 plan.** Test Question V in the Kanovei–Lyubetsky model `L[b]`.
There `CODE` fails, and the forcing is rigid rather than homogeneous. So
it is the natural place where `HOD_y ⊋ HOD[y]` might hold on a comeager
set. If it does, Question V has a "yes" in principle, and the obstruction
to Q under `CODE` is `CODE` itself. If it fails even there, that is
evidence for a ZFC "no".

## 8o. Sixteenth pass (budget pass 2 of 3): the Kanovei–Lyubetsky test, and an inaccessible

Added 2026-11-29. My own arguments, self-checked only.

**The planned test does not apply.** Question V asks for `ℝ ∩ HOD_a` to be
countable. In the Kanovei–Lyubetsky model `L[b]`, `ω₁ = ω₁^L`, so
`ℝ ∩ L ⊆ ℝ ∩ HOD` already has size `ℵ₁`. So that model cannot test
Question V. The reason it fails is general, and it gives the main result of
this pass.

**Theorem 29 (a counterexample needs an inaccessible).** Assume `CODE(b)`
for every real `b`. Suppose there is an anti-dart function that is `OD(a)`,
and no real `b` has `ℝ ⊆ OD(b)`. Then `ω₁` is inaccessible in `L[x]` for
every real `x`. Hence:

`Con(ZFC + CODE + ¬Q) ⟹ Con(ZFC + an inaccessible cardinal).`

*Proof.* Theorem 17 puts us in case 2. There, `I_a(x) = ℝ ∩ OD(a, x)` is
countable for every real `x`. Since `ℝ ∩ L[a, x] ⊆ I_a(x)`, every
`L[a, x]` has only countably many reals, so `ω₁^{L[a,x]} < ω₁`. Taking
`x` to code any given real `r`, we get `ω₁^{L[r]} < ω₁` for every real
`r`. This is the standard criterion for `ω₁` being inaccessible in every
`L[r]`, and in particular in `L`, which gives the consistency statement. ∎
**[paper; the criterion is classical (Solovay; Jech Lemma 26.21), recalled]**

**Corollary 30.** Assume `CODE` for all reals. If `ω₁ = ω₁^{L[r]}` for
some real `r`, then Q holds.

*Proof.* Let `f` be an `OD(a)` anti-dart function. Put
`I_a(r) = ℝ ∩ OD(a, r)`. This set contains the reals of `L[r]` and is
uncountable by the assumed equality of `ω₁`. If `u ∉ I_a(r)`, then for
every `t ∈ I_a(r)`, `f(t)` is countable and `OD(a, r)`. By `CODE(a ⊕ r)`,
it is contained in `I_a(r)`, so `u ∉ f(t)`. The anti-dart condition
gives `t ∈ f(u)` for each such `t`, contradicting the countability of
`f(u)`. Hence `I_a(r) = ℝ`.

Work in `N = HOD_{a,r}`. It contains all reals and the function `f`:
the graph is `OD(a, r)`, and each value `f(t)` and the reals it contains
are `OD(a, r)`. A real in `N` codes an enumeration of any nonempty
`f(t)`, so `N` sees each value as countable and sees the anti-dart
condition on all reals. If `N` had more than `ℵ₁` reals, it could choose
`ℵ₁` distinct reals and then a real outside that set and the union of
their dart sets. Its dart set would have to contain all the chosen
reals. Thus `N` satisfies CH. Its `ω₁` agrees with the ambient `ω₁`
because the models have the same real codes for countable well-orders.
A bijection in `N` from `ω₁` onto `ℝ` gives an `OD(a, r)` well-order
of type `ω₁`, as required. ∎ **[paper; expanded after J3]**

Forcing extensions of `L` or `L[r]` that preserve the relevant `ω₁`
meet the cardinal premise, including Jensen-type and Sacks-type
examples with that preservation. The corollary applies when global
`CODE` also holds.

In any model of `V = L[b]`, CH holds. The `L[b]`-least bijection from
`ω₁` onto the reals gives an `OD(b)` well-order of type `ω₁`. This
applies to the
Kanovei–Lyubetsky example by coding its countable sequence of coordinate
reals into `b`. That example has a countable OD set of reals with no
OD members (Kanovei–Lyubetsky, arXiv:1408.3901v2, Corollary 6.5 and §7),
so it fails global `CODE`.

**Consequence for Question V.** A test model for Question V must have
`ω₁` inaccessible in `L`. In practice that means building over a Lévy
collapse `Col(ω, <κ)` of an inaccessible `κ`. In the plain Solovay model,
the collapse is homogeneous over every `L[y]`, so `HOD_y = L[y] = HOD[y]`
for every real `y`. There Question V has the answer **no**. So any "yes"
needs a rigid (non-homogeneous) forcing on top of the collapse. That is a
Kanovei–Lyubetsky construction relativised to the Solovay model, and it
is out of reach here.

**Position after pass 2.**

- Q holds under `CODE` unless `ω₁` is inaccessible to reals (Theorem 29).
- In that remaining world, Q reduces to Question V (Proposition 26).
- Question V is answered "no" in the Solovay model.

## 8p. Final status (budget pass 3 of 3)

This is the stopping point set on 2026-11-29. The note is frozen here
except for referee fixes.

**Proved (on paper, self-checked; tagged in the text):**

1. *Freiling for nameable functions* (§§1–7). The darts game with
   Σ¹_k-names is a theorem consistent with CH. The level-2 game is won
   iff `ℝ ⊄ L` (Theorem 3). In `L` + `ℵ₁` Cohen reals, CH holds and AX
   holds for every `OD(real)` function (Theorem 5).
2. *Q at low complexity:*
   - Σ¹₂ (Theorem 8);
   - graphs of the form `p[T]` (Theorem 10);
   - Σ¹₃ with sharps (Corollary 11, which depends on an unread link).
3. *Q in test families:*
   - homogeneous products (Theorem 9);
   - products of copies (Theorem 12);
   - one Sacks real (Proposition 15);
   - the Sacks iteration (Proposition 16, which depends on Kanovei §7,
     unread).
4. *Under `CODE`:*
   - Theorem 17 reduces Q to excluding case 2.
   - Theorem 29 shows that case 2 needs `ω₁` inaccessible in every
     `L[r]`. So Q holds under `CODE` in every universe with
     `ω₁ = ω₁^{L[r]}` (Corollary 30).
   - In the remaining case, Propositions 26 and 28 show that the reals'
     Vopěnka filters must carry more than the reals on a comeager set.

**The precise open item.**

**Question V.** Assume `ω₁` is inaccessible to reals. Can `HOD_{a,y} ⊋
HOD_a[y]` hold for comeager many reals `y`? Ideally it would hold with
`OD(a, y)` reals outside `HOD_{a,z}[y]` for every `z`, and `CODE`
preserved. A "no" (in ZFC) proves Q under `CODE`.

**Not addressed (parked):**

- Q without `CODE`;
- a construction of a case-2 model;
- the symbol count of `y ≤_L x`.

The referee brief is `large-numbers/reviews/FREILING-Q-REFEREE-BRIEF.md`.

## 9. Check log

**2026-11-29, self-check** by the author, not independent. Rechecked:
Shoenfield is used only for `Σ¹₂(x)` sets of numbers lying in `L[x]`;
Theorem 3's countable case uses ccc to keep `ℝ ∩ L[x]` countable before
choosing `y`; Theorem 5's density step uses that `ℵ₁` coordinates extend
any finite `s`, and the formula `χ` is uniform in `γ` because the
remaining forcing is isomorphic for each fresh `γ`. Proposition 6 is a
sketch; the `Δ¹₂(x)` claim for `g_N` is the point to check.

**2026-11-29, §8a self-check.** In Theorem 8, Mansfield–Solovay is applied
to the vertical section `f(x)`, which is `Σ¹₂(a, x)` because `R_f` is
`Σ¹₂(a)`. The countable case uses that `ω₁^{L[a]}` is countable, so the
Cohen dense sets over `L[a][x]` are countably many. Lemma 7 needs `n ≥ 1`
for the chain quantifier. The `W_S` remark relies on the recalled
linearity of degrees.

**2026-11-29, §8b self-check.** Theorem 10 uses Mansfield only for the
sections `T(x) ∈ L[T, x]`. Case 1 uses `x ∈ L[T] ⇒ L[T, x] = L[T]`. The
claims that the Martin–Solovay tree is `OD(a)` and that Silver's
well-order in `L[U]` is `Σ¹₃` are recalled, not reread.

**2026-11-29, §8c self-check.** The Kanovei–Lyubetsky facts were read from
the paper (Thm 1.1, Lemmas 7.4–7.5, Cor. 6.5). That CH holds in their model
is my inference (ccc over `L`); the paper does not say it. Theorem 12 needs
the name of `a` to be supported on a countable `A`, and `G(γ') ≤ p(γ)` to be
the only extra requirement for `ρ(p) ∈ G`. Both are true for finite and
countable support. Sacks-degree linearity is still recalled, not reread.

**2026-11-29, §8d self-check.** Theorem 13 uses only (4) at the points
`x ∈ N`, plus `a ∈ N`. The literature status of Lemma S\* comes from reading
1609.01032 (intro and remarks) and 1607.02880. Neither discusses
iterations, and the Sacks proof section was not read.

**2026-11-29, §8e self-check.** Proposition 15: the swaps `h_S` preserve
`[q]`, and genericity of `h_S(s)` follows from `h_S ∈ V` being a
homeomorphism of `[q]`. Proposition 16 needs `e` to fix `r`: `π` maps the
cone below `r` onto `S_ρ`, and `e_S` fixes `1`. It also needs the tail to
stay generic, which holds because the iterands are defined from the model
alone. R and H are unproved here.

**2026-11-29, §8f self-check.** Theorem 17 was read as a statement only;
its proof was not checked. The step from Theorem 17 to cone isomorphism uses
property (3) for subsets of `X`. Flip's P-3/P-4 check is brief. R is quoted
from PR #54's reading of Schilhan. The one unread link is Kanovei §7:
`Perf_ξ` ≅ countable-support `S_ξ` and `M[G] = M[g]`.

**2026-11-29, §8g self-check.** Theorem 17 uses Theorem 13 with
`N = HOD_{a,x}`. Condition (4) is exactly `CODE(a ⊕ x)`, because a countable
`OD` set of `OD(a,x)` reals is an element of `HOD_{a,x}`. Totality uses only
`f(x) ⊆ I_a(x)` and the anti-dart property. The level argument uses that
each level is `OD(a)` and countable. The intersection-lemma step in "Next
attack" is not claimed.

**2026-11-29, §8h self-check.** Proposition 18 uses that `HOD_a` has
countably many reals, so countably many dense sets for `Cohen × Cohen`.
Proposition 19 applies Kuratowski–Ulam to `E` in the plane. The claims
about which models have which property are from Theorems 5, 9 and 12 and
from recalled facts about collapses, not new proofs.

**2026-11-29, §8i self-check.** Proposition 20(1) needs only `CODE(a ⊕ x)`
and the definition of `I(x)`. Part (3)'s cut argument uses that the cut is
`OD(a, x)`, because `C` is `OD(a, x)`. Part (4) uses that `I(y)` is
countable. The closing remark of "Next attack" corrects a first idea: extra
ordinal parameters add nothing, because `OD` already allows them.

**2026-11-29, §8j self-check.** Lemma 22(2) uses `CODE(a)` on fibres that
are `OD(a)` with an ordinal parameter. Part (3)'s claim about the continuum
needs the `ℵ_α` stabilisation first; I have only sketched this. The
"Picture" paragraph uses Vopěnka's theorem, which is classical. The target
theorem in "Next attack" is a conjecture.

**2026-11-29, §8k self-check.** The Cohen tail fact
(`⋂_n M[⟨c_k⟩_{k≥n}] = M`) is recalled, not proved here. Lemma 23 uses that
comeager × comeager is comeager (via dense `G_δ` subsets) and that mutually
generic pairs over a model with countably many reals form a comeager set.

**2026-11-29, §8l self-check.** In the coding test, the facts that `P_w`
adds no reals and is weakly homogeneous are standard Easton facts. The
`CODE` argument reuses Theorem 12's swap with the mutual-genericity
intersection. Lemma 24's two inclusions were checked. After J3,
Corollary 25 explicitly requires two non-ground reals for the product
argument. The existence of a pair with that property remains open here.

**2026-11-29, §8m self-check.** Proposition 26 uses only three facts:
countability of `I(x)`, the fact that Cohen over `H[x]` and Cohen over `H`
give a product-generic pair, and `H[x] ∩ H[y] = H` for product-generic
pairs, which is standard. Corollary 27's uniformity uses the uniform
definability of `H[y]` and of the `OD(a, y)` well-order. Neither
"Next attack" case is proved.

**2026-11-29, §8n self-check.** Proposition 28's countability step uses
totality plus `x ∉ I(z)`. The remaining steps are those of Proposition 26.
The claim that Case B needs BP is a statement about the planned argument,
not a theorem.

**2026-11-29, §8o self-check.** Theorem 29 uses only the countability of
`I_a(x)` in case 2 (Theorem 17) and `ℝ ∩ L[a, x] ⊆ OD(a, x)`. The
"inaccessible to reals" criterion is classical and recalled. The Solovay
model claim uses homogeneity of `Col(ω, <κ)` over `L[y]` for every real
`y`, which is standard.
