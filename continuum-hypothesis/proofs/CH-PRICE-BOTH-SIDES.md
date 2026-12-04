# Pricing both sides of CH

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](README.md).

> **Review status, 2026-12-01 (J36 follow-up): every finite ℵ_n row is
> proved.** For each finite `n ≥ 4`, `ZFC + σ⁽ⁿ⁾ + 2^ℵ₀ = ℵ_n` is
> consistent relative to Con(ZFC), so `2^ℵ₀ = ℵ_n` has a `Π²₁` route at
> ZFC strength. Source:
> [#117](reviews/FINITE-ALEPH-QUOTIENT-INDUCTION-NOTES.md) (stage 0 at
> every intermediate cut, with #112 and #113 generalized; σ⁽ⁿ⁾ is written
> out in its §8a). Refereed once, on paper, by a Claude thread in J36
> ([report](reviews/reports/J36-finite-aleph-quotient.md)): 0 FAILS.
> Question 30 is answered yes for each finite `n`; Lemma L_n is retired.
> `c = ℵ_ω` is impossible (König). This is a status update; it adds no
> new mathematics.

> **Review status, 2026-12-01 (J2 follow-up): the aleph-four row is
> proved.** `ZFC + σ⁽⁴⁾ + 2^ℵ₀ = ℵ₄` is consistent relative to Con(ZFC),
> so `2^ℵ₀ = ℵ₄` has a `Π²₁` route at ZFC strength (Theorem 28, restated
> in §5m). The proof is the stage-0 template of #97 with its reviewed
> inputs, the length-`ω₄` ccc iteration of #112 (no MA) and the explicit
> `Π²₁` sentence of #113. PR #115 refereed the chain once, on paper, and
> found 0 FAILS ([report](reviews/reports/J2-ALEPH4-CHAIN-PR97-112-113.md)).
> This supersedes the 2026-11-30 J2 status below and in the
> dependency status. ℵ₅ was then the
> first open case (closed by the J36 follow-up above). This is a status update; it adds no new mathematics.

Written 2026-11-29. Question: on the project's cost scales, is the
cheapest route to CH much cheaper or dearer than the cheapest route to
¬CH? If one side is much cheaper to name, does that give a naturalness
argument with a number behind it?

Builds on `AXIOMS-THAT-DECIDE-CH.md` (consistency costs, §4a Propositions
A and B), `CH-AND-NAMING.md` (the 535-symbol `CH*`) and
`ASSUMPTION-COST-SCALE.md`. A "route" to a statement `S` is a sentence
`A` consistent with ZFC such that `ZFC + A ⊢ S`.

Tags as elsewhere: **[script]** computed by `ch-naming/both_sides.py`,
**[paper]** argued here and not independently checked, **[classical]**
cited from memory, **[expected]**, **[open]**, **[opinion]**.

Status of each result: `CH-PRICE-CHECKLIST.md`.

## 0. In plain language

The two sides were priced on three axes. Two come out even and one comes
out lopsided.

- **Symbols: a tie.** CH takes 535 symbols in Rayo's language, and ¬CH
  takes 538, the same formula with "not" in front. That is forced: a
  sentence and its negation always cost the same up to one "not". Writing down the answer
  the forcing axioms give, "the continuum is exactly ℵ₂", takes 1,235.
  Martin's Axiom for ℵ₁ dense sets, the standard combinatorial route to
  ¬CH, takes 1,218, so it is slightly *shorter* than the value it implies.
- **Consistency strength: a tie at the bottom.** Both sides cost exactly
  ZFC (Gödel, Cohen). The serious packages on each side cost large
  cardinals, but CH itself never does (`AXIOMS-THAT-DECIDE-CH.md` §1).
- **How complicated the route has to be: lopsided, and this is a
  theorem.** A statement about sets of whole numbers ("every real is
  constructible") already implies CH. **No** statement about sets of whole
  numbers implies ¬CH, and neither does any statement of the form "there
  is a set of reals such that …". The cheapest route to ¬CH must say "for
  every set of reals …". So on the definability scale the routes to CH
  start at the level Π¹₃, inside second-order arithmetic. The routes to
  ¬CH start at Π²₁, a full order higher (Theorem 1).
- **The same holds for naming.** Some second-order naming fact implies CH:
  the 0/1-valued formula `ρ` of `AXIOMS-THAT-DECIDE-CH.md` §4a names 0. No
  second-order naming fact, and no record value, implies ¬CH
  (Corollary 3).
- **Large cardinals shrink the gap but don't close it.** With a proper
  class of Woodin cardinals the second-order route to CH disappears, and
  the cheapest route to CH is CH itself, which has the form "there is a
  set of reals …" (Σ²₁). The cheapest route to ¬CH still has the form "for
  every set of reals …" (Π²₁). That is one quantifier type apart, not a
  whole order (Theorem 4).
- **Pinning the value ℵ₂ costs no more than refuting CH.** For a while
  it looked dearer. Many universes with ℵ₂ reals can't pin ℵ₂ with any
  "for every set of reals …" statement (Theorems 6, 13, 18), and I
  conjectured none could. That conjecture is false. In BPFA universes,
  almost disjoint coding turns Moore's coding of subsets of `ω₁` into a
  statement about reals (Theorem 22). Coding reals by killing
  constructible stationary sets does the same with no large cardinals
  (Theorem 24). So ¬CH and the value ℵ₂ have the same definability
  price, `Π²₁`, at the same consistency strength, ZFC. The model of
  Fischer, Friedman and Zdomskyy does the same for ℵ₃ (Theorem 25).
  The chain of #97, #112 and #113 does the same for ℵ₄ (Theorem 28,
  refereed once in #115), and #117 does the same for every finite ℵ_n
  (refereed once in J36). `c = ℵ_ω` is impossible (König); the next
  case on this line is ℵ_{ω+1} (§6).
- **Is this a naturalness argument?** It is a precise one, but it is not
  new, and it favours *smallness* rather than CH as such. Every upper
  bound "the continuum is at most ℵ_n" has a Σ²₁ form, and no lower bound
  above ℵ₁ has a Σ²₁ route. CH is simply the smallest value. The
  asymmetry has the same shape as "x has a short description" (one
  witness suffices) against "x has no short description" (needs a check
  of every candidate). It is a sharpened, numbered form of Woodin's Σ²₁
  argument for CH. It does not answer the forcing-axiom side's
  maximality argument, which lives at a different level (§4).

## 1. Symbol prices in Rayo's language

`ch-naming/both_sides.py` reuses the encoder and counting convention of
`ch-naming/ch_formula.py` (atom 3, `¬(A)` 3 + |A|, `Qx(A)` 4 + |A|,
`(A)∧(B)` 5 + |A| + |B|, with `∨`, `→` expanded). One new building block
does all the cardinal arithmetic without ordinals or pairs:

```
Small_{-1}(C) :≡ Fin(C)
Small_k(C)    :≡ C is covered by a ⊆-chain of sets each satisfying Small_{k-1}
```

**Lemma 1.** ZFC proves `Small_k(C) ↔ |C| ≤ ℵ_k` for every standard
`k ≥ 0`. *Proof.* Induction on `k`; the case `k = 0` is `Ctbl` of
`CH-AND-NAMING.md` §1. If `C` is covered by a chain of sets of size
`≤ ℵ_{k-1}`, choose a cofinal strictly increasing well-ordered subchain of
length `λ`. Its `α`-th member has at least `|α|` elements, so every
`α < λ` has `|α| ≤ ℵ_{k-1}`, so `λ ≤ ω_k`, and `C` is a union of at most
`ℵ_k` sets of size `≤ ℵ_{k-1}`. Conversely, cover a set of size `ℵ_k` by
the initial segments of an `ω_k`-enumeration. ∎ **[paper; ingredients
classical]**

Then `Le_n :≡ ∃X (Inf(X) ∧ P(X) is covered by a chain of Small_{n-1}
sets)` says `2^ℵ₀ ≤ ℵ_n`, by the argument of `CH-AND-NAMING.md` Lemma 1
with Lemma 1 here in place of the countable case. `Le_1` is `CH*`.

For Martin's Axiom, posets are represented as families of sets ordered by
`⊆` (every poset embeds this way by sending `p` to the set of conditions
below it, which preserves compatibility, antichains and density), and
"filter meeting every `D`" is replaced by "directed subset meeting every
`D`", whose upward closure is such a filter:

```
MA*_{ℵ₁} :≡ ∀P [ every antichain of (P, ⊆) is countable →
               ∀F ( Small_1(F) ∧ every D ∈ F is dense in P →
                    ∃G ⊆ P ( G directed ∧ G meets every D ∈ F ) ) ]
```

ZFC proves `MA*_{ℵ₁} ↔ MA_{ℵ₁}` **[paper]**, and `MA_{ℵ₁}` implies ¬CH,
because `MA_κ` fails for `κ = 2^ℵ₀` (use Cohen forcing and one dense set
per real to avoid it) **[classical]**.

| sentence | symbols | nodes |
|---|---|---|
| `CH*` (`2^ℵ₀ ≤ ℵ₁`) | 535 | 146 |
| `¬CH*` | 538 | 147 |
| `Small_0` = `Ctbl`, `Small_1`, `Small_2` | 306, 463, 620 | 84, 127, 170 |
| `2^ℵ₀ ≤ ℵ₂` | 692 | 189 |
| `2^ℵ₀ = ℵ₂` (`Le_2 ∧ ¬Le_1`) | 1,235 | 337 |
| `2^ℵ₀ ≤ ℵ₃` | 849 | 232 |
| `2^ℵ₀ = ℵ₃` | 1,549 | 423 |
| "`x = n` where `2^ℵ₀ = ℵ_n`", for `n ∈ {1, 2}` | 1,937 | 528 |
| "`(P, ⊆)` is ccc" | 462 | 127 |
| `MA*_{ℵ₁}` | 1,218 | 333 |

**[script]** Each further `Small` level costs exactly 157 symbols, so
`|Le_n| = 535 + 157(n − 1)` and the bound `2^ℵ₀ ≤ ℵ_n` costs linearly in
`n`. The script also checks the encodings of compatibility and density on
the 16-element universe `V₄`, and `Small_0` on `V₃`. That tests the
encodings, not Lemma 1.

**What the table says.**

1. The bare answers are priced the same: `¬CH*` is three symbols longer
   than `CH*`. More generally, if `A` is the shortest sentence ZFC-provably
   *equivalent* to CH, then `¬A` is equivalent to ¬CH, so the shortest
   equivalents of the two sides differ in length by at most 3, in any
   language with a negation symbol. Symbol length of equivalents **cannot**
   separate a sentence from its negation. **[paper, immediate]** For
   one-way routes there is no such symmetry: a short route to CH need not
   negate to a route to ¬CH. The minimal route lengths on both sides are
   **[open]**; the table gives upper bounds.
2. The forcing-axiom *value* is about 2.3 times the price of CH. The
   extra is the upper bound `2^ℵ₀ ≤ ℵ₂`. ¬CH alone does not need it.
3. `MA*_{ℵ₁}` is 17 symbols shorter than "`2^ℵ₀ = ℵ₂`", although it does
   not fix the value. So the shortest *natural axiom* on the ¬CH side is
   about as cheap as writing the forcing-axiom value. On the CH side the
   natural axioms (`V = L`, `◊`) need ordinals and a definition of `L` or
   of stationary sets, which the script doesn't have. **[expected: both
   longer than `MA*_{ℵ₁}`; not computed]**
4. The open item "shortest formula naming the index `n` of `2^ℵ₀ = ℵ_n`"
   (`AXIOMS-THAT-DECIDE-CH.md` §7.3) now has an upper bound for each
   fixed range of `n`. The formula for `n ∈ {1, 2}` names 1 under CH and
   2 under BPFA, (\*), PFA and MM⁺⁺, in 1,937 symbols. A single formula for
   all `n`, with `n` a variable, would need the `Small` recursion as an
   object, and is **[open]**.

So the symbol axis gives no naturalness argument at the level of
equivalents, and point 1 says it never could. Any asymmetry has to show up
either in the minimal lengths of one-way routes, which nobody knows, or in
the *shape* of the routes, which §2 settles.

## 2. The definability price

Place routes in the usual hierarchies: `Σ¹_k`, `Π¹_k` for sentences of
second-order arithmetic (quantifiers over numbers and sets of numbers),
then `Σ²₁` for "there is a set of reals `𝒳` such that `ψ(𝒳)`" with `ψ`
second-order, and `Π²₁` for its negations. Every second-order sentence is
`Σ²₁` (with a dummy `𝒳`). The **definability price** of a statement `S` is
the lowest of these classes containing a route to `S`.

**Theorem 1.** Assume ZFC is consistent.

(a) *No `Σ²₁` route to ¬CH.* If `σ` is `Σ²₁` and ZFC + `σ` is consistent,
then so is ZFC + `σ` + CH. In particular no second-order sentence is a
route to ¬CH.

(b) *A `Π¹₃` route to CH.* "Every set of numbers is constructible",
`∀Y Constr(Y)`, is a `Π¹₃` sentence, true in `L`, that implies CH.

(c) *Nothing lower.* If `σ` is `Σ¹₃` (this includes every `Σ¹₂` and `Π¹₂`
sentence) and ZFC + `σ` is consistent, then so is ZFC + `σ` + ¬CH.

(d) *The bare sentences.* CH is `Σ²₁` and ¬CH is `Π²₁`. Neither is
ZFC-provably equivalent to a sentence of the other class.

So the definability price of CH is exactly `Π¹₃`, and that of ¬CH is
exactly `Π²₁`.

*Proof.* (a) Let `M ⊨ ZFC + σ`, with `σ = ∃𝒳 ψ(𝒳)` and witness `𝒳`.
Force with countable conditions to collapse `2^ℵ₀` onto `ω₁`. This
forcing is σ-closed, so it adds no reals, and it makes CH true. `𝒳` is
still a set of reals of `M[G]`, and `ψ(𝒳)` still holds, because its
quantifiers range over `ℕ` and `P(ℕ)`, which have not changed. So
`M[G] ⊨ σ + CH`. (Countable transitive models, or Boolean-valued models,
make this formal in the usual way.)

(b) `Constr` is `Σ¹₂` (Gödel, Addison), so `∀Y Constr(Y)` is `Π¹₃`. If
every set of numbers is constructible then
`P(ℕ) ⊆ L_{ω₁^L}`, which has size `ℵ₁^L ≤ ℵ₁`.

(c) Let `M ⊨ σ`, `σ = ∃Y θ(Y)` with `θ` `Π¹₂`. Add `ℵ₂` Cohen reals. The
witness `Y` survives and `θ(Y)` stays true by Shoenfield absoluteness, so
`M[G] ⊨ σ + ¬CH`.

(d) CH says "there is a well-ordering of the reals all of whose proper
initial segments are countable". As a set of pairs of reals the
well-ordering is a set of reals. Being a well-ordering means having no
descending ω-sequence, which is a quantifier over reals, and "countable"
means "enumerated by some real". So CH is `Σ²₁`. If ¬CH were equivalent to
a `Σ²₁` sentence `τ`, then by (a) applied to `τ` (consistent, since ¬CH
is) ZFC + `τ` + CH would be consistent, which contradicts `τ ↔ ¬CH`. If
CH were equivalent to a `Π²₁` sentence `π`, then ¬CH would be equivalent
to the `Σ²₁` sentence `¬π`. ∎

**[paper; every ingredient classical. The statements are almost surely
folklore. We did not find them stated in this form. Part (a) restricted
to second-order sentences is Proposition A of `AXIOMS-THAT-DECIDE-CH.md`
§4a, and (b) is the contrapositive of Proposition B there.]**

**Corollary 2 (only the smallest value is certifiable).**

1. For every `n ≥ 1`, "`2^ℵ₀ ≤ ℵ_n`" is `Σ²₁`. *Proof.* A well-ordering
   of ℝ, together with a set of reals assigning to each initial segment a
   well-ordering of it of the form at level `n − 1`, recursively, down to
   segments enumerated by a real. This is the construction of
   `CH-AND-NAMING.md` Proposition 7 iterated. **[paper]**
2. For `n ≥ 2`, no `Σ²₁` sentence is a route to "`2^ℵ₀ = ℵ_n`", or to any
   lower bound `2^ℵ₀ ≥ ℵ_n`. These imply ¬CH, so Theorem 1(a) applies.
3. So among the possible values ℵ₁, ℵ₂, ℵ₃, … of the continuum, **ℵ₁ is
   the only one with a `Σ²₁` route**, and the only one with any
   second-order route.

Upper bounds on a cardinality are certified by one object (an
enumeration). Lower bounds are certified only by the absence of every
candidate enumeration. CH is the case where the upper bound is the whole
answer.

**Corollary 3 (naming).** Call a *second-order naming fact* any sentence
"`φ` names `m`" or "`N_{Σ¹_k}(n) = m`" (or `≥ m`) of
`AXIOMS-THAT-DECIDE-CH.md` §4a. Every such fact is a second-order
sentence, so:

- no consistent second-order naming fact implies ¬CH (Theorem 1(a));
- the naming fact "`ρ` names 0" is equivalent to `∀Y Constr(Y)` and so
  implies CH (Theorem 1(b)).

So second-order naming can certify CH and can never certify ¬CH. Put
differently: from the record table of second-order naming alone, written
out to any length, one can sometimes read off that CH holds, and never
that it fails. **[paper]**

## 3. With large cardinals

The `Π¹₃` route of Theorem 1(b) is "every real is constructible", which
refutes `0#`, so it is unavailable once there are large cardinals. Let LC
be "there is a proper class of Woodin cardinals".

**Theorem 4.** Assume ZFC + LC is consistent.

(a) If `σ` is any second-order sentence and ZFC + LC + `σ` is consistent,
then so is ZFC + LC + `σ` + ¬CH. So over ZFC + LC there is no second-order
route to CH, and the definability price of CH is `Σ²₁`, achieved by CH
itself.

(b) Theorem 1(a) holds with LC added. So over ZFC + LC the price of ¬CH is
still `Π²₁`.

*Proof.* (a) Take a model of ZFC + LC + `σ` and add `ℵ₂` Cohen reals. This
is a small forcing, so LC survives, and with a proper class of Woodin
cardinals every second-order sentence keeps its truth value under set
forcing **[classical: Woodin]**. So `σ` and ¬CH hold. (b) The collapse in
Theorem 1(a) is small and preserves LC. ∎ **[paper; ingredients
classical]**

| | route to CH | route to ¬CH | gap |
|---|---|---|---|
| over ZFC | from `Π¹₃` (second order) | from `Π²₁` (third order) | a whole order |
| over ZFC + LC | from `Σ²₁` (CH itself) | from `Π²₁` | one quantifier type |
| symbols, shortest known equivalent | 535 | 538 | 3 |
| consistency strength | ZFC | ZFC | none |

## 4. Does this give a naturalness argument?

**What it proves.** The asymmetry is a theorem with a precise measure:
CH is the unique value of the continuum that a single set of reals can
certify, and without large cardinals a second-order sentence can
certify it. ¬CH has no certificate below "for all sets of reals". That is
a numbered version of what `AXIOMS-THAT-DECIDE-CH.md` §2.1 called the
one-sidedness of CH.

**Why it is not a new argument for CH.** **[opinion]**

1. It is Woodin's Σ²₁ argument in sharper dress. Woodin's Σ²₁
   absoluteness theorem (`CH-AND-NAMING.md` Proposition 7) says that,
   given enough large cardinals, CH decides every `Σ²₁` question that
   forcing can decide, the same way in every universe. Theorem 1(a) is
   the cheap half of that: every `Σ²₁` sentence that holds anywhere
   survives the move to CH. Woodin himself later argued for ¬CH (through
   Ω-logic) and then for `V = Ultimate L` (CH). So the Σ²₁ argument alone
   has not settled opinion. **[classical, from memory; Koellner's
   "The Continuum Hypothesis" survey describes the history]**
2. It rewards minimality. By Corollary 2 the measure prefers the smallest
   value of any cardinal characteristic it is applied to. For the same
   reason it would prefer `V = L`, which most set theorists reject as
   too restrictive. A preference for what can be certified by one witness
   is an Occam-type principle. The forcing-axiom side argues from the
   opposite principle, maximality: make everything true that could be
   true.
3. The other side has a maximality theorem of its own, at a different
   level. Woodin's (\*) makes the `Π₂` theory of `(H(ω₂), ∈, NS_{ω₁})`
   as large as possible (`AXIOMS-THAT-DECIDE-CH.md` §2.4), at the cost of
   ω Woodin cardinals. Quantifiers over `H(ω₂)` are quantifiers over
   subsets of `ω₁`. Coded by sets of reals (a subset `S ⊆ ω₁` becomes the
   set of codes of ordinals in `S`), a `Π₂` sentence over `H(ω₂)` becomes
   roughly `Π²₂`. So the CH side is maximal for a lower and smaller
   fragment (`Σ²₁`), and the ¬CH side for a higher and larger one
   (`Π²₂` over `H(ω₂)`). **[expected for the coding level; not checked]**

So the measured asymmetry is real, but the verdict it gives depends on
whether one prices by *certificate complexity* (CH wins, by a whole order
without large cardinals and by one quantifier type with them) or by
*maximality* (the forcing axioms win at `H(ω₂)`). What the cost scale adds
is that these really are two different coordinates, as with the two
coordinates of `ASSUMPTION-COST-SCALE.md` §0, and that symbol length
cannot separate the sides at all.

## 5. Can a `Π²₁` sentence pin the continuum at ℵ₂?

Added 2026-11-29, second pass. The definability price of ¬CH is `Π²₁`.
The price of "`2^ℵ₀ = ℵ₂`" is at least `Π²₁`, and at most a conjunction of
a `Σ²₁` and a `Π²₁` sentence (the value itself, Corollary 2). If no `Π²₁`
sentence implies it, the answer the forcing axioms give costs strictly
more on this axis than bare ¬CH. This section does not settle that. It
proves that one large family of models can never be pinned this way, and
reduces the question to finding a single kind of `Σ²₁` sentence.

**In plain language.** A "for every set of reals …" statement stays true
when you pass to a smaller universe that has the same reals. There are
universes with exactly ℵ₂ reals sitting on top of smaller universes with
the same reals that count them as ℵ₃, ℵ₄, or more. In those, no such
statement can know the continuum is ℵ₂. The count ℵ₂ comes from the outer
universe having collapsed a cardinal, and that collapse is invisible to
statements about sets of reals that the inner universe already has.

**Lemma 5 (`Π²₁` goes down, `Σ²₁` goes up).** Let `W ⊆ V` be models of ZFC
with the same reals. Every `Π²₁` sentence true in `V` is true in `W`, and
every `Σ²₁` sentence true in `W` is true in `V`.

*Proof.* `P(ℝ)^W ⊆ P(ℝ)^V`, and for a fixed set of reals `𝒳` the truth of
a second-order `ψ(𝒳)` depends only on `ℕ`, `ℝ` and `𝒳`, which the two
models share. So a counterexample in `W` is one in `V`, and a witness in
`W` is one in `V`. ∎ **[paper, immediate]**

**Theorem 6 (Cohen–collapse models).** Let `M ⊨ ZFC + GCH` (for example
`L`, or `L` with large cardinals preserved by small forcing), and `n ≥ 3`.
In `M` let `ℂ` add `ω_n` Cohen reals (finite conditions) and let `ℙ` be
the collapse of `ω_{n−1}` onto `ω₁` with countable conditions. Let `G × H`
be `M`-generic for `ℂ × ℙ`, and put `W = M[G]` and `V = M[G][H]`. Then:

1. `W ⊨ 2^ℵ₀ = ℵ_n`;
2. `V ⊨ 2^ℵ₀ = ℵ₂` (so ¬CH holds in `V`);
3. `W` and `V` have the same reals.

*Proof.* (1) `ℂ` is ccc and `(ω_n^ω)^M = ω_n` under GCH. (3) In `M`, `ℂ`
is ccc and `ℙ` is σ-closed, so by Easton's lemma `ℙ` adds no ω-sequences
of ordinals over `M[G]` **[classical: Easton's lemma, Jech Lemma
15.19]**. (2) Read the product the other way: `V = M[H][G]`. `ℙ` is
σ-closed of size `ℵ_{n−1}` in `M`, so `M[H]` has the same `ω₁` and the
same reals, collapses `ω₂, …, ω_{n−1}` and keeps `ω_n^M`, which becomes
`ω₂^{M[H]}`. Every countable set of ordinals of `M[H]` is in `M`, so
`M[H] ⊨ ℵ₂^{ℵ₀} = ℵ₂`. Then `G` adds `ℵ₂^{M[H]}` Cohen reals over `M[H]`
by a ccc forcing, giving continuum `ℵ₂`. ∎ **[paper; ingredients
classical]**

**Corollary 7.** For each `n ≥ 3`, the model `V` of Theorem 6 satisfies
`2^ℵ₀ = ℵ₂`, but every `Π²₁` sentence true in `V` is consistent with
`2^ℵ₀ = ℵ_n` (it holds in `W`, by Lemma 5). So the `Π²₁` theory of a
Cohen–collapse model does not imply any bound on the continuum below
`ℵ_n`. In particular a `Π²₁` route to "`2^ℵ₀ = ℵ₂`", if there is one,
must be false in all of these models. **[paper]**

*A warning, from the CH side.* The same picture occurs with CH: adding
`ℵ₂` Cohen reals to `L` and then collapsing `ω₂` with countable conditions
gives a universe with CH whose same-reals inner model `L[G]` has ¬CH
(`CH-AND-NAMING.md` Proposition 2 and Easton's lemma). So the `Π²₁` theory
of *that* universe doesn't pin CH either, yet CH has a `Π²₁` route,
`∀Y Constr(Y)`, which is true in `L`, and `L` has no smaller universe with
the same reals. So Corollary 7 can't refute a route by itself. A route
for ℵ₂ would have to be true only in universes that, like `L`, can't be
shrunk while keeping their reals. **[paper]**

**Proposition 8 (what a route would need).** A `Π²₁` sentence `τ` is a
route to "`2^ℵ₀ = ℵ₂`" if and only if its negation `σ` is a `Σ²₁` sentence
such that

- ZFC ⊢ "CH or `2^ℵ₀ ≥ ℵ₃`" → `σ`, and
- ZFC + ¬`σ` is consistent.

By Lemma 5, such a `σ` holds in every model that has an inner model with
the same reals and continuum other than ℵ₂. So it holds in all the
Cohen–collapse models of Theorem 6, though they have continuum ℵ₂. It must
also hold in every model of Martin's Axiom with continuum ℵ₃. ∎ **[paper,
immediate]**

So the question becomes: **is there a statement "there is a set of reals
such that …" that every universe with a continuum other than ℵ₂ satisfies,
together with the Cohen–collapse universes, and that some universe with
continuum ℵ₂ refutes?** The forcing-axiom universes are the natural
candidates for the one that refutes it.

**Evidence against a route [opinion].** The known derivations of
`2^ℵ₀ ≤ ℵ₂` all pass through an *existential* object at the level of sets
of reals: Moore's coding of reals by ordinals below `ω₂` from BPFA or MRP,
and the Todorcevic–Moore route through the open colouring axioms (which
uses `𝔟 = ℵ₂`, and `𝔟 ≤ ℵ₂` is `Σ²₁`). The open colouring axioms themselves
have the shape "for every set of reals there is a set of reals …", i.e.
`Π²₂`. None of this is a proof.

### 5a. Forcing-axiom universes resist shrinking

Added 2026-11-29, third pass.

**What Moore's coding does and doesn't do.** Moore's `υ_AC`
("Set mapping reflection", §4, read 2026-11-29 **[checked]**) fixes a
ladder system `C̄` on `ω₁` and says, for each `A ⊆ ω₁`, that there is an
uncountable `δ < ω₂` and a continuous increasing sequence
`⟨N_ξ : ξ < ω₁⟩` cofinal in `[δ]^ω` whose ladder-counting function
`w` reads off `A` along a club. BPFA implies it (§5 there), and it gives
`2^ℵ₀ = 2^ℵ₁ = ℵ₂` (Thm 1.3, Props 4.1, 4.2). It is a `Σ₁` statement over
`H(ω₂)` with parameters `C̄` and `A`, so its witnesses pass *up* to larger
universes, not down. An inner model `W` with the same reals need not
contain the witnesses `(δ, N̄)`. So the coding alone does **not** stop
a BPFA universe from being shrunk. **[paper]**

**Where ω₂ goes.** Let `W ⊆ V` have the same reals, `V ⊨ 2^ℵ₀ = ℵ₂` and
`W ⊨ 2^ℵ₀ = κ > ℵ₂^W`. `ω₂^V` is regular in `V`, hence a regular cardinal
of `W`, and `ω₂^W ≤ ω₂^V ≤ κ` (the second because `ℝ` has `V`-size `ℵ₂`
and `W`-size `κ`). So `ω₂^V` is either `λ^{+W}` for some `W`-cardinal
`λ ≥ ω₁`, or weakly inaccessible in `W`. (In Theorem 6 it is
`ω_n^W = (ω_{n−1}^W)^{+W}`.) **[paper]**

**Theorem 9.** Suppose `V` satisfies ¬`□(ω₂)` (no coherent, unthreaded
sequence of clubs of length `ω₂`), which PFA implies **[classical:
Todorcevic; from memory]**. If `W ⊆ V` has the same reals and a larger
continuum, then `ω₂^V` is weakly inaccessible in `W`, or `ω₂^V = λ^{+W}`
with `W ⊨ ¬□_λ`.

*Proof.* Suppose `ω₂^V = λ^{+W}` and `⟨C_α⟩` is a `□_λ`-sequence in `W`:
coherent clubs `C_α ⊆ α` of order type `≤ λ`. It stays coherent in `V`.
A thread would be a club `D ⊆ ω₂^V` with `D ∩ α = C_α` at its limit
points, so `ot(D) ≤ λ + 1 < ω₂^V`, impossible for a club in a regular
cardinal. So `V ⊨ □(ω₂)`. ∎ **[paper; standard argument]**

**Corollary 10.** No Cohen–collapse model of Theorem 6 over `L` (or over
any `M` satisfying `□` everywhere) satisfies PFA. More generally, a
universe of PFA or MM can be shrunk to a same-reals universe with larger
continuum only if that smaller universe has a failure of square at the
cardinal that becomes `ω₂`, and by Jensen that already needs `λ^+`
Mahlo in `L` **[classical, from memory]**. So the forcing-axiom
universes are of the "hard to shrink" kind that a `Π²₁` route would need
(§5, the warning). **[paper]**

BPFA is below a Mahlo cardinal in strength (`AXIOMS-THAT-DECIDE-CH.md`
§2.3), and ¬`□(ω₂)` needs `ω₂` weakly compact in `L`, so BPFA does not
imply ¬`□(ω₂)` and Theorem 9 says nothing about it.

### 5b. The loophole in Theorem 9 is real: Mitchell's model

Added 2026-11-29, fourth pass. Theorem 9 leaves one case open: `ω₂^V`
weakly inaccessible in the smaller universe. That case happens, in a
universe where square fails at `ω₂`.

**Proposition 11 (Mitchell's model shrinks).** Let `M ⊨ ZFC` with `κ`
inaccessible, and let `𝕄(κ)` be Mitchell's forcing: a condition is a pair
`(p, q)` with `p` a condition adding Cohen reals indexed by `κ` and `q` a
countable partial function on `κ` with `q(α)` an `Add(ω, α)`-name for a
condition adding a subset of `ω₁` (equivalently, collapsing `α`). Let
`V = M[G]` for `G` generic, and let `W = M[G₀]` where `G₀` is the Cohen part.
Then:

1. `V ⊨ 2^ℵ₀ = ℵ₂ = κ` **[classical: Mitchell 1972; Abraham 1983]**;
2. `W ⊨ 2^ℵ₀ = κ` with `κ` weakly inaccessible (Cohen forcing of size `κ`
   over an inaccessible);
3. `W` and `V` have the same reals;
4. if `κ` is weakly compact in `M`, then `V` has the tree property at `ω₂`
   **[classical: Mitchell]**, and so `V ⊨ ¬□(ω₂)` (`□(ω₂)` gives an
   `ω₂`-Aronszajn tree) **[classical: Todorcevic; from memory]**.

*Proof of 3.* `𝕄(κ)` is a projection of `Add(ω, κ) × 𝕋`, where `𝕋` is the
"term forcing" of the second coordinates, which is σ-closed in `M`
**[classical: Abraham's analysis]**. So `V ⊆ M[G₀ × K]` for some
`K` generic for `𝕋`, and by Easton's lemma `M[G₀ × K]` has the same reals as
`M[G₀]`. Conversely `G₀ ∈ V`, since the first coordinate is a projection
of `𝕄(κ)` onto the Cohen forcing. ∎ **[paper, from the classical
analysis]**

**Corollary 12.**

1. The `Π²₁` theory of Mitchell's model is consistent with a weakly
   inaccessible continuum. So it implies no bound on the continuum at all,
   although `2^ℵ₀ = ℵ₂` there.
2. ¬`□(ω₂)` does not make a universe unshrinkable. A proof that PFA
   universes cannot be shrunk would have to use more of PFA than its
   square failures. **[paper]**

So the picture after §5–5b: the universes with continuum ℵ₂ that one can
analyse by a *product* of "add the reals" and "collapse, adding no reals"
are all shrinkable, and their `Π²₁` theory pins nothing. A `Π²₁` route to
ℵ₂, if there is one, lives only in universes that are not of that
product form.

### 5c. Unshrinkable is not enough: the Cohen model

Added 2026-11-29, fifth pass. The warning in §5 says a `Π²₁` route to ℵ₂
can only hold in universes that can't be shrunk. Such universes exist
with continuum ℵ₂, but the first example still pins nothing.

**Unshrinkable examples.** If `ω₃^V = ω₃^L`, no inner model `W ⊆ V` with
the same reals has a larger continuum. *Proof.* `L ⊆ W`, so
`ω₃^W ≥ ω₃^L = ω₃^V`. If `W ⊨ 2^ℵ₀ ≥ ℵ₃`, an injection of `ω₃^W` into `ℝ`
lies in `V`, so `V ⊨ 2^ℵ₀ ≥ ℵ₃`. ∎ So `L[G]`, with `G` adding `ℵ₂` Cohen
reals to `L`, cannot be shrunk. **[paper, immediate]** (Forcing-axiom
universes are the other way: BPFA makes `ω₂` inaccessible in `L`, so
`ω₃^L < ω₂`.)

**Theorem 13 (`Σ²₁` truth reflects down the Cohen models).** Let
`M ⊨ ZFC`, `κ > λ ≥ ω₁` cardinals of `M` with `(λ^{ℵ₀})^M = λ`, and `σ` a
`Σ²₁` sentence. If adding `κ` Cohen reals to `M` makes `σ` true, so does
adding `λ` Cohen reals.

*Proof.* By weak homogeneity, `M ⊨ "1 ⊩_{Add(ω,κ)} ψ(𝒳̇)"` for some name
`𝒳̇` for a set of reals, where `σ = ∃𝒳 ψ(𝒳)`. In `M`, take
`N ≺ H(θ)` of size `λ`, closed under countable sequences, with
`λ ∪ {𝒳̇} ⊆ N`. Put `I = N ∩ κ`, so `Add(ω, I) ≅ Add(ω, λ)`, and let `𝒳̇_I`
be the pairs in `𝒳̇` whose real-name and condition lie in `N`. Every
condition of `Add(ω, I)` and every countable (nice) name for a real of
`M[G↾I]` lies in `N`, by countable closure. Now show, by induction on the
projective formula `φ`, that for conditions `p` and real-names in `N`,

```
p ⊩_{Add(ω,κ)} φ(ẋ, 𝒳̇)   iff   p ⊩_{Add(ω,I)} φ(ẋ, 𝒳̇_I).
```

The atomic case `ẋ ∈ 𝒳̇` uses elementarity of `N` to find the dense set of
witnesses inside `N`; `ẋ = ẏ` and arithmetic atoms are absolute because
`Add(ω, I)` is a complete suborder. The quantifier step `∃x` uses
elementarity to take a witnessing name in `N`, and the converse uses that
every `Add(ω, I)`-name is an `Add(ω, κ)`-name. At the top, `1 ⊩_I ψ(𝒳̇_I)`,
so `M[G↾I] ⊨ σ`. ∎ **[paper; a standard Löwenheim–Skolem reflection
argument for Cohen forcing, not checked against a source]**

**Corollary 14.** Every `Π²₁` sentence true in the Cohen model
`M[Add(ω, ω₂)]` (continuum ℵ₂ when `M ⊨ GCH`) is true in `M[Add(ω, κ)]`
for every `κ ≥ ω₂`, where the continuum is `κ^{ℵ₀}`. So the `Π²₁` theory
of the ℵ₂ Cohen model, which cannot be shrunk, still pins nothing.
Likewise `M[Add(ω, ω₁)] ⊨ CH` has a `Π²₁` theory consistent with ¬CH,
matching Theorem 1(b): the route `∀Y Constr(Y)` is false there.
**[paper]**

So "cannot be shrunk" is necessary for a `Π²₁` route but far from
sufficient. Both mechanisms found so far, shrinking (Lemma 5) and
reflecting down (Theorem 13), say the same thing: `Σ²₁` truth is
witnessed by small objects, so it moves from big continua to small ones,
and `Π²₁` truth moves the other way. A universe whose `Π²₁` theory pins ℵ₂
must defeat both. That means its sets of reals must not be reconstructible
from any ℵ₂-sized piece of a larger universe's.

### 5d. The known principles that pin ℵ₂ are all `Π²₂`

Added 2026-11-29, sixth pass. Coding subsets of `ω₁`, ordinals below `ω₂`
and `ω₁`-sequences of countable sets by sets of reals (through codes for
countable ordinals), each principle below has the shape "for every set of
reals there is a set of reals such that …" (`Π²₂`). The inner witness is
an object of size ℵ₁, not a real. **[paper, for the classification]**

| principle | gives | inner witness | source |
|---|---|---|---|
| Moore's `υ_AC` (every `A ⊆ ω₁` is coded by some `δ < ω₂` and a club sequence `N̄`, given a ladder system) | `2^ℵ₀ = 2^ℵ₁ = ℵ₂` | `(δ, N̄)`, size ℵ₁ | Moore, "Set mapping reflection", Props 4.1, 4.2; follows from BPFA, and forceable from an inaccessible (Asperó, as reported there) **[checked]** |
| `OCA_T + OCA_ARS` | `2^ℵ₀ = ℵ₂` | an uncountable homogeneous set; a countable decomposition into homogeneous sets | Moore, PAMS 130 (2002), abstract **[checked]** |
| Woodin's `ψ_AC` | `2^ℵ₁ = ℵ₂` | `α < ω₂` and a bijection `ω₁ → α` | **[classical, from memory]** |

The literature also shows that the halves and the `ℵ₁`-sized fragments
don't pin anything:

- `OCA_ARS` is consistent with `2^ℵ₀ = ℵ₃`, from ZFC alone (Gilton–Neeman,
  arXiv 1904.10516, Thm 1.3) **[checked: statement]**. Farah: `OCA_T` for
  sets of size ℵ₁ is consistent with any continuum; full `OCA_T` with
  continuum above ℵ₂ is open **[as reported in Gilton–Neeman's
  introduction]**.
- PFA restricted to posets of size ℵ₁ (`PFA(ℵ₁)`) is consistent with
  `2^ℵ₀ = κ` for every regular `κ ≥ ℵ₂`, by an ℵ₂-cc proper forcing over
  GCH. That model also has Moore's measuring principle, Baumgartner's
  axiom for ℵ₁-dense sets, `OCA_T` for ℵ₁-sized sets and the P-ideal
  dichotomy for ℵ₁-generated ideals (Asperó–Golshani, arXiv 2209.01395,
  Thm 0.1) **[checked: abstract and statement]**. Whether PFA for
  ℵ₂-cc posets allows a larger continuum is their open Question 0.2.
- Similarly, the forcing axiom for finitely proper posets of size ℵ₁ is
  consistent with a large continuum (Asperó–Mota, arXiv 1203.1235, Thm
  1.3) **[checked: statement]**.

**Conjecture 15 (refuted in §5i).** No consistent `Π²₁` sentence implies `2^ℵ₀ = ℵ₂`, so
the definability price of the forcing-axiom value is strictly above that
of ¬CH. **[open; evidence: §5, §5a–c, and the table above]**

**A family to test it on.** The Asperó–Golshani forcings `ℙ_κ` give a
uniform family of models, `PFA(ℵ₁) + 2^ℵ₀ = κ` for every regular `κ`, and
`κ = ℵ₂` is one of them. If Theorem 13 has an analogue for this family
(every `Σ²₁` truth of the `ℙ_{ω₃}`-model holds in the `ℙ_{ω₂}`-model),
then the `Π²₁` theory of a `PFA(ℵ₁)` model with continuum ℵ₂ pins
nothing. That is the closest available analogue of a forcing-axiom
universe that the reflection method can reach.

### 5e. Reflection for the Asperó–Golshani forcing, reduced to one lemma

Added 2026-11-29, seventh pass. From the paper (arXiv 2209.01395, §1,
read 2026-11-29 **[checked: definitions and Lemmas 1.4–1.7]**): over GCH,
with `κ` regular and a bookkeeping `φ : κ → H(κ)`, a condition of `P_α` is
a pair `p = (F_p, Δ_p)`. `F_p` is a finite function from a subset of `α` to
`ω₁` (codes for conditions in `ℵ₁`-sized posets chosen by `φ`), and `Δ_p` is
a finite *symmetric system* of countable models `N ≺ (H(κ); ∈, Φ)` with
markers `ρ ≤ α`. The `P_α` form an iteration with `P_κ = ⋃_α P_α`. They
are proper and `ℵ₂`-Knaster (Lemmas 1.6, 1.7), and `P_κ` forces
`PFA(ℵ₁)_{<κ} + 2^ℵ₀ = κ` (Thm 0.1).

Fix `κ = ω₃`. In `V`, let `X ≺ H(θ)` have size `ℵ₂`, be closed under
`ω₁`-sequences (possible by GCH), contain `H(ω₂)`, `φ` and the iteration,
and have `X ∩ ω₃ = γ ∈ ω₃`.

**Lemma Q (to be checked).** `P_κ ∩ X` is a complete suborder of `P_κ`.

**Theorem 16 (conditional on Lemma Q).** Let `G` be `V`-generic for `P_{ω₃}`
and `G_X = G ∩ X`. Then:

1. `V[G_X] ⊨ 2^ℵ₀ = ℵ₂`, and `V[G] ⊨ 2^ℵ₀ = ℵ₃`;
2. every `Σ²₁` sentence true in `V[G]` is true in `V[G_X]`, so every `Π²₁`
   sentence true in `V[G_X]` is true in `V[G]`;
3. **[expected]** `V[G_X] ⊨ PFA(ℵ₁)`.

*Proof sketch.* (2) is the proof of Theorem 13, with `P ∩ X` in place of
`Add(ω, I)`. If `p ∈ G` forces `σ = ∃𝒳 ψ(𝒳)` with name `𝒳̇`, elementarity
puts such `p` and `𝒳̇` in `X`. Countable closure puts every countable real-name
of `P ∩ X` in `X`. The induction on `ψ` needs only that `P ∩ X` is a
complete suborder, which is Lemma Q, and elementarity for the witness
steps. Weak homogeneity is not needed, because the same generic is used on
both sides. (1): `P ∩ X` has size `ℵ₂`, is `ℵ₂`-cc and adds a real at each of
the `ℵ₂` stages in `γ`. (3): `X` is closed under `ω₁`-sequences, so every
`P ∩ X`-name for an `ℵ₁`-sized poset, built from `ℵ₁` antichains of size
`≤ ℵ₁`, lies in `X`. The bookkeeping `φ ∩ X` lists it unboundedly often
below `γ`. The argument of Theorem 0.1 should then run inside `X`; this is
not checked. ∎ **[paper, conditional]**

So, given Lemma Q, a universe of `PFA(ℵ₁)` with continuum ℵ₂ has a
`Π²₁` theory that holds in a universe with continuum ℵ₃, and Conjecture 15
holds for it.

**Where Lemma Q can fail.** The natural reduction of `p ∈ P` to `P ∩ X` is
`(F_p ∩ X, Δ_p ∩ X)`. Two things need checking.

- `Δ_p ∩ X` must be a symmetric system. Clause (4) of Definition 1.1 says
  that for models `N₀, N₁` with `δ_{N₀} < δ_{N₁}` some `N₁'` of the same height
  as `N₁` contains `N₀`. The witness `N₁'` in `Δ_p` may lie outside `X`. Since
  `X` is closed under countable sequences, a countable model belongs to `X`
  iff it is a subset of `X`. So the question is whether the isomorphism
  `Ψ_{N₁', N₁}` (which fixes `N₁' ∩ N₁`) can be used to replace `N₁'` by a copy
  inside `X`.
- Amalgamation: every `q ≤ p ∩ X` in `P ∩ X` must be compatible with `p`.
  For countable models in `Δ_p` this is Lemma 1.7 (genericity). For an
  `ℵ₂`-sized `X` there is no such lemma in the paper. In Neeman's two-type
  side conditions the analogous restriction to a transitive node is
  complete by design, which is one reason to expect the lemma to hold for
  a suitably chosen `X`, perhaps after adding `X` itself as a node.

### 5f. Lemma Q holds, and the reflection is general

Added 2026-11-29, eighth pass. Lemma Q does not need the side conditions
at all. It follows from the `ℵ₂`-chain condition.

**Lemma 17.** Let `P` be `ℵ₂`-cc, `P ∈ X ≺ H(θ)`, and `X^{ω₁} ⊆ X`. Then
`P ∩ X` is a complete suborder of `P`.

*Proof.* Two conditions of `X` that are compatible in `P` have a common
extension in `X`, by elementarity, so `P ∩ X` has the same compatibility
relation. Let `A` be a maximal antichain of `P ∩ X`. It is an antichain of
`P`, so `|A| ≤ ℵ₁`, so `A ∈ X` by closure. `X` satisfies "every condition is
compatible with a member of `A`", so by elementarity `A` is maximal in
`P`. ∎ **[paper; standard]**

**Theorem 18 (`Σ²₁` truth reflects to `ℵ₂`-sized pieces).** Let `P`, `X` be
as in Lemma 17, `G` `V`-generic for `P`, and `σ` a `Σ²₁` sentence. If
`V[G] ⊨ σ` then `V[G ∩ X] ⊨ σ`. Consequently every `Π²₁` sentence true in
`V[G ∩ X]` is true in `V[G]`.

*Proof.* Take `p ∈ G` and a name `𝒳̇` with `p ⊩ ψ(𝒳̇)`. By elementarity they
can be taken in `X`, and `p ∈ G ∩ X`. A nice `P ∩ X`-name for a real is a
countable union of antichains of size `≤ ℵ₁`, so it lies in `X`. The
induction of Theorem 13 then goes through with `P ∩ X` for `Add(ω, I)`:
the negation and quantifier steps use elementarity to find witnesses in
`X`, and the converse directions use Lemma 17 (a set dense in `P ∩ X` below
`p` is predense in `P` below `p`). ∎ **[paper]**

If `|X| = ℵ₂` and the ground satisfies GCH, `V[G ∩ X]` has continuum at
most `ℵ₂`, since `P ∩ X` has size `ℵ₂`, is `ℵ₂`-cc, and real-names have size
`ℵ₁`.

**Consequences.**

1. Theorem 13 is the special case `P = Add(ω, κ)`.
2. Theorem 16 is now unconditional for items 1 and 2: the `ℵ₂`-model
   `V[G ∩ X]` of the Asperó–Golshani forcing has a `Π²₁` theory that holds
   in their `ℵ₃`-model `V[G]`. Item 3 (`PFA(ℵ₁)` in `V[G ∩ X]`) is still
   only expected.
3. **Conjecture 15 holds for every universe of the form `V[G ∩ X]`** with
   `P` an `ℵ₂`-cc forcing that makes the continuum larger than `ℵ₂`. This
   covers the Cohen, random, Mitchell-type, Asperó–Golshani and
   Asperó–Mota constructions, and any other "small posets" forcing axiom
   obtained by an `ℵ₂`-cc iteration over GCH.

**What is left.** The universes this does not reach are those whose
continuum ℵ₂ comes from collapsing a large cardinal to `ω₂`: BPFA (from a
reflecting cardinal), PFA and MM (from a supercompact). Their forcings
are `κ`-cc for the large cardinal `κ`, not `ℵ₂`-cc, and there is no version
of the construction with a larger continuum to reflect from. Full PFA
forces exactly ℵ₂. So the question narrows to a single sharp form:

**Question 19.** For a model `V'` of BPFA (or PFA), is the `Π²₁` theory of
`V'` consistent with `2^ℵ₀ ≥ ℵ₃`? Equivalently: is there any model
`V'' ⊨ ZFC + 2^ℵ₀ ≥ ℵ₃` (a forcing extension of `V'` is the natural place
to look) such that every `Σ²₁` truth of `V''` holds in `V'`? If yes for
every model, Conjecture 15 holds for forcing-axiom universes too. If no
for some `V'`, then by compactness finitely many `Π²₁` truths of `V'`, whose
conjunction is again `Π²₁`, prove `2^ℵ₀ ≤ ℵ₂`. Together with ¬CH (also
`Π²₁` and true in `V'`) that is a `Π²₁` route to `2^ℵ₀ = ℵ₂`. Conjecture 15
would then fail, and the forcing-axiom value would be exactly as cheap as
¬CH. **[paper, immediate]**

### 5g. The conjecture as a statement about ZFC

Added 2026-11-29, ninth pass.

**Proposition 20.** Conjecture 15 is equivalent to:

> ZFC + ¬CH and ZFC + `2^ℵ₀ ≥ ℵ₃` prove the same `Σ²₁` sentences.

*Proof.* Every `Σ²₁` consequence of ¬CH is one of `2^ℵ₀ ≥ ℵ₃`, so only one
direction matters. Suppose `σ` is `Σ²₁`, ZFC ⊢ `2^ℵ₀ ≥ ℵ₃ → σ`, but
ZFC + ¬CH ⊬ `σ`. Then `τ = ¬σ ∧ ¬CH` is a consistent `Π²₁` sentence (a
conjunction of two `Π²₁` sentences), and it implies `2^ℵ₀ ≤ ℵ₂`, so it is a
`Π²₁` route to `2^ℵ₀ = ℵ₂`. Conversely, a `Π²₁` route `τ` gives `σ = ¬τ`,
which follows from `2^ℵ₀ ≥ ℵ₃` but not from ¬CH, since `τ` is consistent
with ¬CH. ∎ **[paper, immediate]**

So the conjecture is a Löwenheim–Skolem principle for `Σ²₁` theories:
whatever a large continuum forces to exist among the sets of reals, a
continuum of ℵ₂ already forces. Theorem 18 proves the model-by-model
version for ℵ₂-sized pieces of ℵ₂-cc extensions, and Lemma 5 for shrinkable
universes.

**Why a separator is hard to write down.** A separator `σ` must follow in
ZFC from `2^ℵ₀ ≥ ℵ₃`. The natural candidates say "there is a set of reals
`A` of size `ℵ₂` with property `Φ`". But no projective property can force a
set to have size at least `ℵ₂`. If `Φ(A)` held for some `A` of size `ℵ₂`,
collapsing `|A|` to `ℵ₁` by a σ-closed forcing would keep `Φ(A)` (same
reals, same `A`). So a separator has to get its size information from the
interaction of `A` with all the reals, not from `A` alone. **[paper]**

**A candidate shrinking for BPFA.** Let `V' = L[G]` with `G` generic for the
standard BPFA iteration `⟨P_α : α < κ⟩` from a reflecting `κ`, and let
`R_α = ℝ ∩ L[G_α]`. Then

```
W = L[⟨R_α : α < κ⟩]
```

is a model of ZFC with the same reals as `V'`. `W` contains every real and
the order in which the reals appear, but not obviously the generic
subsets of `ω₁` that collapse the cardinals below `κ`, since those are not
coded by reals. If some `λ < κ` that the iteration collapses is still a
cardinal in `W`, then `κ ≥ ω₃^W`. Then `W` is a same-reals inner model of
`V'` with continuum at least `ℵ₃`, and by Lemma 5 BPFA's `Π²₁` truths in `V'`
pin nothing. Theorem 9 does not block this, because BPFA does not imply
¬`□(ω₂)`. **[open]**

### 5h. BPFA universes cannot be shrunk

Added 2026-11-29, tenth pass. The candidate of §5g fails, and for a
general reason.

**Theorem 21.** Let `V' ⊨ BPFA` and let `W ⊆ V'` be an inner model of ZFC
with the same reals. Then `P(ω₁)^W = P(ω₁)^{V'}` and `W ⊨ 2^ℵ₀ = ℵ₂`, with
the same `ω₂`.

*Proof.* `W` has the same `ω₁` (it has every real, hence a code for every
countable ordinal), so it contains an almost disjoint family
`⟨a_ξ : ξ < ω₁⟩` of infinite subsets of `ω`. BPFA implies `MA_{ℵ₁}`, and
under `MA_{ℵ₁}` every `A ⊆ ω₁` is coded by a real `r` relative to this family:
`ξ ∈ A` iff `r ∩ a_ξ` is finite **[classical: Solovay's almost disjoint
coding]**. Since `r ∈ W` and the family is in `W`, `A ∈ W`. So `W` has every
subset of `ω₁`, every collapse of an ordinal below `ω₂^{V'}` to `ω₁` (coded
by a subset of `ω₁`), and so `ω₂^W = ω₂^{V'}`. It also contains
`L(P(ω₁))^{V'}`. Moore's `υ_AC` holds in `V'` (BPFA), and its witnesses
`(δ, N̄)` are coded by subsets of `ω₁`, so Prop 4.1 of "Set mapping
reflection" runs inside `L(P(ω₁))`: there is an injection of
`P(ω₁)/NS` into `ω₂` there, so `2^ℵ₁ ≤ ℵ₂` there, and `W` inherits a
well-ordering of `ℝ` of length `ω₂`. ¬CH passes down by Lemma 5 (it is
`Π²₁`). ∎ **[paper; ingredients classical or checked in Moore]**

The proof only uses `MA_{ℵ₁}` (for `P(ω₁)`) and `υ_AC` (for the bound). So:
**every universe of `MA_{ℵ₁} + υ_AC` is unshrinkable**, including every
model of BPFA, PFA and MM. The `L[⟨R_α⟩]` of §5g contains all of `P(ω₁)` by
this argument, which settles the decisive sub-question there (yes, it runs
Moore's coding).

**Where this leaves Question 19.** For BPFA universes:

- shrinking (Lemma 5) is impossible (Theorem 21);
- reflection (Theorem 18) needs the universe to be an `ℵ₂`-sized piece of
  an `ℵ₂`-cc extension with a larger continuum.

So Conjecture 15 for BPFA now hinges on one thing: **can BPFA be forced by
an `ℵ₂`-cc forcing over a ground where `ω₂` is already the reflecting
cardinal, in a way that has a longer version with continuum `ℵ₃`?**
Concretely: let `V₀` be `L` after the Lévy collapse of a reflecting `κ` to
`ω₂` (σ-closed, so GCH, CH and `ω₂ = κ`, reflecting in `L`). Look for an
`ℵ₂`-cc forcing `Q` of length `ω₃` in `V₀` such that, for `X` as in Lemma 17,
`V₀[G ∩ X] ⊨ BPFA`. If one exists, Theorem 18 gives a BPFA universe whose
`Π²₁` theory holds in a universe with continuum `ℵ₃`.

The obstacle is visible. BPFA needs genericity for proper posets of size
up to the continuum (Moore's coding posets have size `ℵ₂`), while
Asperó–Golshani's `ℵ₂`-cc method handles posets of size `ℵ₁` only, and
`PFA(ℵ₁)` does not imply BPFA (it is consistent with a large continuum).
Their Question 0.2 (PFA for `ℵ₂`-cc posets with a large continuum) is the
same obstacle seen from the other side. **[open]**

### 5i. Conjecture 15 is false: a `Π²₁` route to ℵ₂ from BPFA

Added 2026-11-29, eleventh pass. The almost disjoint coding that made
BPFA universes unshrinkable (Theorem 21) also turns Moore's `Π²₂`
principle into a `Π²₁` one. The inner witness, a subset of `ω₁`, becomes a
*real* once an almost disjoint family is given as a parameter, and the
parameter can be universally quantified.

**The sentence.** Let `τ_M` say:

> For every set of reals `P` coding (i) an almost disjoint family
> `⟨a_ξ : ξ < ω₁⟩`, (ii) a partition `⟨S_n : n < ω⟩` of `ω₁` and (iii) a
> ladder system `C̄` on `ω₁` (all indexed through codes for countable
> ordinals), and for every real `x`, there is a real `s` such that the set
> `E = {ξ : s ∩ a_ξ finite}` codes a bijection `e : ω₁ → δ` onto an ordinal
> `δ` and a continuous, cofinal, increasing sequence `⟨N_ξ : ξ < ω₁⟩` in
> `[δ]^ω` that witnesses Moore's `υ_AC(A_x)` for `C̄`, where
> `A_x = ⋃_{n ∈ x} S_n`.

**`τ_M` is `Π²₁`.** Its only set-of-reals quantifier is the leading
`∀P`. Everything after it quantifies over reals: decoding `E` from `s`
("`s ∩ a_ξ` finite"), well-foundedness of the order coded by `E` (no
descending ω-sequence), cofinality of `N̄` (every countable subset of `δ`,
coded by a real, lies in some `N_ξ`), continuity, and Moore's counting
function `w`, which only uses transitive collapses of countable sets and
the ladders. **[paper]**

**Theorem 22.**

1. ZFC + `τ_M` ⊢ `2^ℵ₀ ≤ ℵ₂`.
2. BPFA ⊢ `τ_M` (and ¬CH).

So `τ_M ∧ ¬CH` is a `Π²₁` sentence, consistent relative to a reflecting
cardinal, that implies `2^ℵ₀ = ℵ₂`.

*Proof.* (1) In ZFC fix an almost disjoint family of size `ℵ₁`, a
partition of `ω₁` into `ω` stationary sets (Solovay), and a ladder system,
and code them as `P`. For each real `x`, `τ_M` gives a witness over some
`δ_x < ω₂`; let `δ_x` be the least possible. If `δ_x = δ_y` with witnesses
`N̄^x`, `N̄^y`, the two club sequences in `[δ]^ω` agree on a club of indices.
At limits of that club the right-hand side of Moore's condition is the
same for both, so `A_x` and `A_y` agree on a club. If `n ∈ x Δ y` then
`S_n ⊆ A_x Δ A_y` would be nonstationary, a contradiction. So `x ↦ δ_x` is
injective from `ℝ` into `ω₂`. This is the argument of Moore's Prop 4.1,
restricted to the sets `A_x`. (2) BPFA implies `υ_AC` for every `A ⊆ ω₁`
and every ladder system (Moore, §5) **[checked as stated there; that the
ladder system is arbitrary is our reading of "fix a sequence"]**. Code
the witness `(e, N̄)` as a subset of `ω₁` and use `MA_{ℵ₁}` (from BPFA) to
code it by a real relative to the given family (Solovay). ∎ **[paper]**

**Consequences.**

- **Conjecture 15 is false** (if a reflecting cardinal is consistent). The
  definability price of "`2^ℵ₀ = ℵ₂`" is exactly `Π²₁`, the same as bare
  ¬CH. The forcing-axiom value costs no more than ¬CH on this axis.
- Everything in §5–5h stays true and now reads as *where* the route can
  hold. `τ_M` must fail in every shrinkable universe (Lemma 5), every
  Cohen–collapse or Mitchell model, and every `ℵ₂`-sized piece of an
  `ℵ₂`-cc extension with a larger continuum (Theorem 18). That includes the
  Asperó–Golshani `ℵ₂`-models, so `PFA(ℵ₁)` does not prove `τ_M`. It holds
  in BPFA universes, which Theorem 21 already showed resist shrinking.
- §5d's observation that the known pinning principles are `Π²₂` was
  correct as stated but misleading. Combined with `MA_{ℵ₁}` coding, the
  inner existential over sets of reals collapses to one over reals.
- The asymmetry of §2 survives only at its first level. CH has a `Σ²₁` form
  and ¬CH does not (Theorem 1). Among the *values* of the continuum, ℵ₁ is
  `Σ²₁`-certifiable, and ℵ₂ is `Π²₁`-certifiable (given BPFA here, and from ZFC alone in §5j).
  The `ℵ₃` route in §5k uses the FFZ model.

### 5j. The route needs no large cardinals

Added 2026-11-29, twelfth pass. `τ_M` got its certificate from Moore's
oscillation coding, and that needs a reflection argument (BPFA, or the
inaccessible in Asperó's construction that Moore mentions in §5 of *Set
mapping reflection*). Only two things matter for a `Π²₁` route, though. Each
real needs a *real* certificate naming an ordinal below `ω₂`, and two
different reals must not be able to name the same ordinal. Constructible
stationary sets give both at ZFC strength.

**Lemma 23 (normal form).** Over ZFC, `∃ real s ∀ set of reals Q φ(s,Q)`
is equivalent to `∀F ∃s φ(s, F_s)`, where `F` ranges over sets of reals
coding an `ℝ`-indexed family `⟨F_s : s ∈ ℝ⟩`. So a matrix that mixes real
quantifiers with *universal* set quantifiers is still `Π²₁`, as long as no
existential set quantifier appears.

*Proof.* (⇒) Take the witness `s` and set `Q = F_s`. (⇐) If the left side
fails, then for every `s` some `Q` makes `φ(s,Q)` false. Choose one `Q_s`
for each `s`, using AC on `ℝ`, and let `F = ⟨Q_s⟩`. Then `F` refutes the
right side. ∎

**A shared code for the constructible data.** Use this for §5j with
`k = 2` and for §5k with `k = 3`. Write `κ_j = ω_j^L`, with
`κ_0 = ω`. A set of reals `U` codes an extensional membership relation
with domain exactly `ℝ`, together with a level relation and satisfaction
tables. Every real is a label. Use fixed tags for the three relations
and encode tagged tuples separately from the labels they contain. The
guard on `U` requires the following.

1. The membership relation is well-founded: no real codes an infinite
   descending sequence of labels. Ordinal labels are recognized by
   transitivity and the membership order.
2. The level relation, indexed by all ordinal labels, starts at the empty
   level, takes unions at limits, and takes exactly the subsets definable
   with parameters over the preceding level at successors. Check the
   last rule in both directions, by ranging over formulas and finite
   tuples of labels. The satisfaction table satisfies the Tarski
   recursion, with the quantifier step ranging over the labels in the
   relevant level. Every label must occur in some level.
3. The resulting structure contains its first `k` uncountable cardinals,
   as detected by the function graphs in the structure.

The Mostowski collapse and induction on the levels identify a valid
code with an actual `L_λ`. All guard tests quantify only over numbers
and reals. In particular a real can code a countable sequence of reals,
and the code `U` itself supplies the membership and satisfaction
relations used by the tests.

In the range `c := 2^ℵ₀ ≥ ℵ_k` the guard is nonvacuous: label
`L_{c+ω}` by the reals, using the initial ordinal of `c`. Every valid
code in that range has `|λ| = c` and therefore `λ ≥ c ≥ κ_k`. All
constructible bijections needed to detect noncardinals below `κ_k` have
hereditary `L`-size below `κ_k` and occur in
`L_{κ_k} = H_{κ_k}^L`. The actual `L`-cardinals have no shorter
bijections anywhere in `L`. Thus the designated cardinals in any valid
code in this range are the true `κ_j`, and the code contains the
relativization domains `L_{κ_j}` for reading the fixed definitions.
Use one further universal set-of-reals challenge `J` to rule out an
ambient injection from any represented `κ_j` into `κ_{j-1}`,
`1 ≤ j ≤ k`. When a genuine code is present, this enforces
`κ_j = ω_j` by induction, since `κ_j ≤ ω_j` always. In the intended
cardinal-preserving extensions every valid code passes this check.

**Ambient tests.** The payload of a certificate is decoded by the
canonical constructible families on actual ordinals. Labels in `U`
provide coordinates for testing that payload and can vary between
codes. A decoded club is tested for closure and unboundedness over all
labels of the relevant ordinal, and for disjointness from the
canonically read stationary set. For the opposite bit use a universal
set of reals `D` selecting labels of ordinals: if it forms an ambient
club then it must meet the stationary set. Every actual club has such a
code for each valid `U`, including clubs outside `L`.

In each sentence the quantifiers have the form
`∀U ∀J ∀x ∃s ∀D` followed by a second-order matrix. For valid `U` the
matrix requires the alignment test and all certificate tests. For other
`U` it makes no requirement. Pack finitely many real witnesses into
`s` and use Lemma 23 to move the ambient club challenge into the
leading universal block. This gives the asserted `Π²₁` form. To obtain
an upper bound, use one genuine `U` and recover the actual stationary
pattern from the two-sided tests. If `c < ℵ_k`, the upper bound
`c ≤ ℵ_k` already holds.

**The sentence `σ_L`.** Use the `k = 2` code above. Over
`L_{κ_2}` use the stationary family `⟨S_β : β < κ_2⟩` of
[Fischer–Friedman, Lemma 14](https://www.logic.univie.ac.at/~dsyfriedman/papers/joint.vera.pdf).
It uses a fixed constructible diamond sequence on `κ_1`, with each
`S_β` guessing the `L`-least subset of `κ_1` coding `β`.
Different subsets have a first difference, so the corresponding
stationary sets have bounded intersection. Put
`S_{δ,n} = S_{ω·(δ+1)+n}` and reserve `S_0`. Fix the
`L`-least almost disjoint family `⟨a_ξ : ξ < κ_1⟩` of infinite
subsets of `ω` and constructible pairing functions for the payload,
all read over `L_{κ_2}`.

For every real `x` require a real `s` such that the set
`{ξ < κ_1 : s ∩ a_ξ is finite}` has two tagged parts. One is the
canonical subset of `κ_1` coding some `δ < κ_2`, checked by comparing
it with the code for `δ` read from `L_{κ_2}`. The other is a sequence
of clubs `C_n ⊆ κ_1` disjoint from `S_{δ,n}` for each `n ∈ x`.
For every `n ∉ x` require `S_{δ,n}` to meet every ambient club in
`κ_1`. Use the guard, alignment and normal form above.

**Theorem 24.**

1. ZFC + `σ_L` ⊢ `2^ℵ₀ ≤ ℵ₂`.
2. If ZFC is consistent, so is ZFC + `σ_L` + `2^ℵ₀ = ℵ₂`.

So `σ_L ∧ ¬CH` is a `Π²₁` route to `2^ℵ₀ = ℵ₂` at the consistency
strength of ZFC. The reflection hypothesis in Theorem 22 belongs to
its particular route via `τ_M`.

*Proof of 1.* In the nontrivial range choose a genuine code. For each
`x`, let `δ_x` be the least block for which it has a certificate.
That block determines `x` as exactly the set of `n` for which
`S_{δ_x,n}` is nonstationary in the ambient universe. Thus
`x ↦ δ_x` injects the reals into `κ_2`. ∎ **[paper]**

*Proof of 2.* In `L` use a countable-support iteration divided into
`ω₂` blocks, each of countable length, with one fresh block index
`δ < ω₂` at a time. At the start of each block, schedule one total
name for a real `x` from an earlier stage. Add a Cohen real at the
block, shoot a club through each `ω₁ ∖ S_{δ,n}` with `n ∈ x`
using countable closed conditions ordered by end-extension, and
almost disjointly code the ordinal tag and the resulting clubs into
one real. Include a dummy real for unscheduled blocks. The almost
disjoint coding has finite stems and finite protection sets and is
ccc. Flattening the countable blocks gives an iteration of length
`ω₂`.

Every club-shooting iterand is `S_0`-proper. For a countable
elementary submodel containing the parameters with
`M ∩ ω₁ ∈ S_0`, the bound on the intersection with the set being
killed lies in `M`. Meet the dense sets in `M` by end-extension
and append `M ∩ ω₁`. The Cohen and coding steps are proper.
Fischer–Friedman Lemmas 10–13 give preservation of `S_0` and
`ω₁`, the `ℵ₂`-chain condition and CH at stages of length
less than `ω₂`. The iterands have size at most `ℵ₁` at each
stage by CH, as required by those lemmas. Equivalently one can
apply the lemmas inductively through each initial segment and
then at the final stage.

Here is the name bookkeeping in the ground model. Schedule each
pair `(β,i)` cofinally often, where `i < ω₂` indexes a listing
of the nice names for reals at stage `β < ω₂`; skip slots before
the name is available. Each stage has a dense presentation of
size at most `ℵ₂`. To see this, represent iterands on ordinals
below `ω₁` and use names for coordinate values given by
antichains of size at most `ℵ₁` in the earlier dense presentations.
The GCH count `(ℵ₂)^ℵ₁ = ℵ₂` bounds these names and the
countable-support conditions using them.

A nice name for a real uses countably many antichains of size
at most `ℵ₁`, so the same count bounds the number of such
names by `ℵ₂`. In the final iteration their conditions use at
most `ℵ₁` coordinates altogether, so the support is bounded in
`ω₂`. The name therefore belongs to an earlier list.
The `ω₂` Cohen stages give distinct reals, and these name bounds
give at most `ℵ₂` reals.

For a negative bit `n ∉ x`, let `ε` be the start of block
`δ` and choose `p ∈ G_ε` forcing that bit. Factor the iteration
as the initial segment `P_ε` followed by its tail in `L[G_ε]`.
In the initial segment every kill uses a different index, so its
stationary set has bounded intersection with `S_{δ,n}`. The
end-extension argument makes those iterands `S_{δ,n}`-proper,
and the other iterands are proper. Lemmas 10–11 therefore preserve
`S_{δ,n}` into `L[G_ε]`. There the tail has a trivial iterand
at slot `(δ,n)`, since `p` decided the bit. All other kill
slots again use different indices. The same argument and Lemmas
10–11 preserve `S_{δ,n}` through the tail. The positive
witnesses and their real codes persist.
Each real has a scheduled block and the extension preserves
`ω₁, ω₂` and has `c = ℵ₂`, so it satisfies `σ_L`. ∎
**[paper, using the cited iteration lemmas]**

**Where this leaves the CH comparison.**

- The definability price of `2^ℵ₀ = ℵ₂` is `Π²₁` at ZFC strength. That is
  the same price, at the same strength, as ¬CH. The value the forcing
  axioms favour costs nothing extra on any of our three axes, except the
  symbol count of §1 (1,235 against 538).
- `σ_L` is much less natural than `τ_M`. It refers to data in `L`, and
  its consistency proof builds a forcing extension of `L` for the purpose. On the cost scale that changes
  nothing. A naturalness argument would have to rank *which* `Π²₁`
  sentences count, and §4 already said the definability scale can't do
  that.
- §5–5h now describe where routes like `σ_L` live. `σ_L` passes down to
  same-reals inner models (Lemma 5) and forces their continuum to be at
  most `ℵ₂`, so a universe satisfying it is unshrinkable by Lemma 5 alone.
  It needs `ω₂^L = ω₂`, which is consistent with Theorem 9 and with
  Corollary 14, since its model is not a Cohen model.

**The same idea one cardinal up.** For `2^ℵ₀ = ℵ₃` copy the template. Use
`ω₂ = ω₂^L` and `ω₃ = ω₃^L`, an `L`-almost disjoint family of size `ℵ₂`,
and stationary subsets `S_{δ,n}` of `ω₂ ∩ cof(ω)` for `δ < ω₃^L`. Then
the proof of Theorem 24(1) gives `2^ℵ₀ ≤ ℵ₃`. The whole difficulty moves
into the forcing. It needs Solovay coding of subsets of `ω₂` (an
`MA_{ℵ₂}`-type step, which is ccc), interleaved with club shooting
through subsets of `ω₂` (countably closed but not ccc). It must preserve
`ω₁`, `ω₂` and the never-killed stationary sets, over a length-`ω₃`
iteration. That is a two-cardinal iteration problem of the kind the
side-condition methods of §5d (Neeman, Asperó–Mota, Gilton–Neeman) were
built for.

### 5k. ℵ₃ has a `Π²₁` route too: the Fischer–Friedman–Zdomskyy model

The construction in
[Fischer–Friedman–Zdomskyy, *Cardinal characteristics, projective
wellorders and large continuum*, §2](https://www.dmg.tuwien.ac.at/zdomskyy/coding_ma_final_2012.pdf)
gives over `L` a model of MA + `2^ℵ₀ = ℵ₃` with a lightface
`Δ¹₃` well-order of the reals (Theorem 2.9). Its mixed-support
preliminary forcing adds Suslin trees and records them by killing
constructible stationary sets. The finite-support ccc iteration
then codes ordered pairs of reals by specializing or branching
those trees.

**The sentence `σ³`.** Use the `k = 3` code of §5j. Read the FFZ
stationary family `⟨S_ξ : 1 < ξ < κ_3⟩` over `L_{κ_3}` and
their almost disjoint family `⟨B_η : η < κ_2⟩` of subsets of
`κ_1` over `L_{κ_2}`. Fix the same real-to-`κ_1` coding
family `⟨a_ξ⟩` as in §5j. A real `R` codes a subset of
`κ_1` by finite intersections. Split that subset into tagged
parts by a fixed constructible pairing. For each `n < ω` the
parts specify an `X_n ⊆ κ_1`, a node set `T_n ⊆ κ_1` and
a witness on the nodes. The second almost disjoint decoding is
`Z_n = {η < κ_2 : X_n ∩ B_η is bounded in κ_1}`.

Require that for every real `x` there are reals `y` and `R`
with the following properties:

1. The FFZ tags in each `Z_n` agree with the canonical
   `L`-least ordinal tags `W_{ω·α+n}` and `W_{ω·α}` for
   one block index `0 < α < κ_3`. The FFZ club part of
   `Z_n` gives a club in `κ_2` disjoint from
   `S_{κ_1·(ω·α+n)+γ}` for every `γ ∈ T_n`.
2. The node set `T_n` specifies a tree of height `κ_1` using
   the FFZ `L`-least bijection from `(ω^{<κ_1})^L` to
   `κ_1`, ordered by extension of sequences. Write
   `x∗y = {2m : m ∈ x} ∪ {2m+1 : m ∈ y}`, and
   `Δ(u) = {2m : m ∈ u} ∪ {2m+1 : m ∉ u}`.
   If `n ∈ Δ(x∗y)` the witness is a map into `ω` that
   separates distinct comparable nodes. Otherwise it is a branch
   of order type `κ_1`.
3. For every `γ ∉ T_n`, the corresponding
   `S_{κ_1·(ω·α+n)+γ}` meets every ambient club in `κ_2`.

The witness function or branch is packed as a graph or node set
using the same constructible pairing on `κ_1`. The tree test,
the decoding and the positive club tests are second-order over
the labels and `R`. Use the guard and cardinal alignment of
§5j, and apply Lemma 23 to the ambient club challenge in clause 3.
Thus `σ³` is `Π²₁`.

**Theorem 25.**

1. ZFC + `σ³` ⊢ `2^ℵ₀ ≤ ℵ₃`.
2. `σ³ ∧ 2^ℵ₀ ≥ ℵ₃` holds in the Fischer–Friedman–Zdomskyy
   model, so it is consistent relative to ZFC.

*Proof of 1.* Use a genuine code in the nontrivial case. At a given
`α`, the ambient stationary pattern fixes every `T_n` and the
canonical bijection fixes the tree order. Assign each `x` its
least admissible `α`. If two distinct reals share a block, the
two interleaved pairs give different `Δ`-patterns. For a bit
where they differ, the same tree would have a branch of order
type `κ_1 = ω₁` and a specializing map to `ω`, which is
impossible. This injects the reals into `κ_3`. ∎ **[paper]**

*Proof of 2.* Let `P₀` be FFZ's mixed-support preliminary forcing.
It supplies `X_{ω·α+n}` coding `Z_{ω·α+n}`, whose even
part supplies the ordinal tags and the actual kill clubs. The
definition of `K²` on preprint p. 3 confirms the decoding
polarity: the side set is a countable subset of `Z` and adding an
index to it bars later points from its `B_η`. For an index
outside `Z`, points of `B_η` can be added arbitrarily high
because each intersection with a protected set is bounded and
there are only countably many protected sets. FFZ Proposition 2.3 preserves `S_{ω₁·(ω·α+n)+γ}` whenever
`γ ∉ T_{ω·α+n}`. The proof of Proposition 2.3 in the September
2012 preprint needs the corrections to Claim 2.5 and its closing
genericity step recorded in [J5](reviews/reports/J5-PR53-aleph2-aleph3.md#outside-the-brief).
The journal version was not compared. Propositions 2.2, 2.3 and 2.6 give cardinal
preservation for `P₀`. The ccc quotient also preserves these
stationary sets: for each ordinal `β < ω₂`, a countable
maximal antichain decides a point of a named club above `β`.
Closure points of a ground-model function bounding the possible
decisions give a ground-model club forced into the named club.
The positive kill clubs stay clubs in the quotient.

Each real appears in a bounded initial segment of the ccc
iteration. In the FFZ ordering by first appearance and then name,
a Cohen real added at a later successor stage provides a later
partner. The pair bookkeeping described in the forward direction
of FFZ Lemma 2.8 chooses a comparison stage `α`. Its
`Q⁰_α` specializes or adds a branch to each
`T_{ω·α+n}` according to `Δ(x∗y)`. These witnesses persist
to the final model. In that model, pack the actual
`X_{ω·α+n}`, node sets, and specializing maps or branches
into one subset `E` of `ω₁`. The usual almost disjoint
forcing has finite stems and finite protection sets from `E`
and is σ-centered. Apply `MA_{ℵ₁}` to the dense sets requiring
eventual protection for indices in `E` and arbitrarily large
intersection points for indices outside `E`. The resulting
real codes exactly `E`. Its decoded data work with every
valid labelling of the constructible structure. Thus the actual
FFZ model satisfies `σ³`, and it has `c = ℵ₃`. ∎
**[paper, using the cited FFZ construction]**

**Consequences.**

- The values ℵ₂ and ℵ₃ each have a `Π²₁` route at ZFC strength. The
  definability price separates only ℵ₁ (`Σ²₁`, Corollary 2) from every
  value reached so far (`Π²₁`).
- Corollary 2 gives a `Σ²₁` census for the upper bound `c ≤ ℵ₃`
  and a `Π²₁` lower bound `c ≥ ℵ₃` by negating `c ≤ ℵ₂`. The
  route in Theorem 25 gives the upper bound within a `Π²₁` sentence
  by testing ambient stationarity. Its conjunction with the lower bound
  is a `Π²₁` route to the exact value.
- Pattern: Theorem 24 coded at `ω₁` and reached ℵ₂. FFZ code at `ω₂` and
  reach ℵ₃. Each extra value costs one more level of constructible
  stationary sets and one more almost disjoint coding step. FFZ's own
  closing question, whether MA with a `Δ¹₃` well-order can have a larger
  continuum, is open. So **ℵ₄ is the first open case**. *(Status
2026-12-01: ℵ₄ is now settled without MA; see §5m, Theorem 28.)*

### 5l. Every ℵ_n: the ZFC half is uniform, the forcing half is one lemma

Added 2026-11-29, fourteenth pass.

**Why the simplest ideas fail.** A certificate must be a real, and two
different reals must not be able to name the same ordinal. That splits
into two requirements.

1. **The index.** Naming an ordinal `α < ω_n^L` costs nothing. Put a
   universally quantified well-order `W` of a set of reals, of type at
   least `ω_n^L`, in the antecedent, and let the certificate name `α` as
   the `W`-rank of a real.
2. **The pattern.** "Bit `k` of `x` is 1" has to be a property `P(α,k)`
   such that `P` and `¬P` cannot both hold. Each half must be either
   witnessed by a real or stated by a universal set quantifier.

   - If `P` is first order over reals, it can only see objects of size
     `ℵ₁` through a fixed reference family. `L` has only `ℵ₁` reals, so
     only `ℵ₂` such families and objects, which is not enough past ℵ₂.
   - A universally quantified family `∀W` does not help either. `W` could
     be chosen after the fact to make any given real code any given set,
     so `¬P` fails.

   So the reference families must be definable, and must climb the
   cardinals.

**The chain.** Under `ω_k = ω_k^L` for `k ≤ n`, fix in `L` by
definitions the following.

- The coding chain:
  - an almost disjoint family of reals `⟨a_ξ : ξ < ω₁⟩`;
  - for each `1 ≤ k < n−1`, a family `⟨B^{(k)}_η : η < ω_{k+1}⟩` of
    subsets of `ω_k` with pairwise bounded intersections.

  Then a real `R` decodes to
  `X₁ = {ξ : R ∩ a_ξ finite} ⊆ ω₁`. Each next set is
  `X_{k+1} = {η : X_k ∩ B^{(k)}_η bounded} ⊆ ω_{k+1}`, ending at
  `X_{n−1} ⊆ ω_{n−1}`. Every decoding step is first order over reals,
  given a code for `L_γ`, which we take universally quantified as in §5j.
- `S⃗ = ⟨S_ξ : ξ < ω_n⟩`: stationary subsets of `ω_{n−1} ∩ cof(ω_{n−2})`
  with pairwise nonstationary intersections. There are `2^{ℵ_{n−1}} = ℵ_n`
  of them in `L`.

**The sentence `σ^{(n)}`.**

> For every real `x` there are reals `y`, `R` such that `R`'s chain
> gives:
> 
> - an ordinal `α < ω_n^L`;
> - sets `T_k ⊆ ω₁` with kill-clubs for the `S_{ξ(α,k,γ)}` with
>   `γ ∈ T_k`;
> - a specializing map for each `k ∈ Δ(x∗y)`;
> - a cofinal branch for each `k ∉ Δ(x∗y)`.
> 
> And for every `k` and every `γ ∉ T_k`, `S_{ξ(α,k,γ)}` meets every club
> in `ω_{n−1}`.

Here `ξ(α,k,γ)` is a fixed pairing into `ω_n`. For `n = 3`, use the
FFZ indices, tree order and payload tags of §5k.

**Proposition 26.** `σ^{(n)}` is `Π²₁`, and ZFC + `σ^{(n)}` ⊢
`2^ℵ₀ ≤ ℵ_n`.

*Proof.* Being `Π²₁` follows as in §5j–5k. For fixed `n`, use the
same constructible guard with its first `n` uncountable cardinals. When
`c ≥ ℵ_n` a genuine code supplies labels for every club in `ω_{n−1}`.
If `c < ℵ_n` the conclusion already holds. Injectivity is word for word
the proof of Theorem 25(1): a shared block would make one tree both
special and branched. ∎ **[paper]**

**Conjecture 27.** For each `n ≥ 3`, `σ^{(n)} ∧ 2^ℵ₀ ≥ ℵ_n` is
consistent relative to ZFC. Hence every `ℵ_n` with `n ≥ 2` has a `Π²₁`
route, and only ℵ₁ is cheaper.

*Status 2026-12-01: proved for every finite `n`, refereed once.* `n = 3`
is FFZ (Theorem 25), `n = 4` is Theorem 28, and `n ≥ 5` is #117 with
the sentence σ⁽ⁿ⁾ of its §8a (the #113 form, not the template above),
refereed in J36 with 0 FAILS. Lemma L_n below is retired in favour of
#117's stage 0. The text below is the 2026-11-29 record.

**The intended model.** This is FFZ lifted, with the only change in
stage 0. Over `L`:

- **Stage 0.**
  - (a) Add `ℵ_n` Suslin trees with countable conditions (Jech). This
    is countably closed and `ℵ₂`-cc under CH.
  - (b) Record each tree by killing `S_{ξ(α,k,γ)}` for `γ ∈ T_{α,k}`,
    shooting clubs through complements in `ω_{n−1}`. Since
    `S_ξ ⊆ cof(ω_{n−2})`, conditions of size `ℵ_{n−2}` are
    `<ω_{n−2}`-closed. Distributivity at `ω_{n−2}` needs the complement
    to be fat, as at `ω₂` in FFZ.
  - (c) Code each kill-club down the chain:
    `ω_{n−1} → ω_{n−2} → … → ω₁`. Each step is the closed, well-behaved
    "higher" almost disjoint coding.
- **Stage 1.** Run FFZ's finite-support ccc iteration, now of length
  `ω_n`. It switches trees and codes the switch witnesses and the
  `X₁`'s into reals.

  ccc forcing keeps every unkilled `S_ξ` stationary, because for regular
  `λ ≥ ω₂` every new club in `λ` contains a ground club. The
  Suslin-preservation arguments of FFZ live entirely at `ω₁`, so they
  do not care about `n`.

**The one lemma.** Everything above `ω₁` happens in stage 0. So
Conjecture 27 reduces to:

> **Lemma L_n.** Stage 0 (a)–(c), iterated with supports suited to each
> level, preserves all cardinals and every `S_ξ` that is not killed.

For `n = 3`, Lemma L₃ is FFZ's first stage. For `n ≥ 4` it is the kind
of statement proved in "coding the universe" by killing nonreflecting
stationary sets level by level (Jensen; Friedman). **[sketch; nothing
here checked for n ≥ 4]**

**Not this route: Abraham–Shelah.** Abraham and Shelah (arXiv
math/9408214) get MA, `2^ℵ₀ = κ` with `κ` inaccessible, and a `Δ²₁`
well-order. They code bit `k` of `r` by whether the club filter on
`ℵ_{δ(r)+2(k+1)}` has generating number `λ^+` or `λ^{++}`. Both
alternatives are `Σ²₁` or `Π²₂` statements about families of clubs, so
neither half is a real-sized certificate. Their map `r ↦ δ(r)` gives a
`Δ²₁` well-order, not a `Π²₁` route. **[read in summary]**

### 5m. Lemma L₄, and so a `Π²₁` route to ℵ₄

**Current status (2026-12-01): proved, refereed once.** The proposed
Lemma L₄ below is a historical sketch and is no longer used. It is
replaced by the stage-0 template, and Theorem 28 is restated below for
#113's sentence and #112's iteration. The fifteenth- and sixteenth-pass
text is kept as the research record.

**Stage-0 theorem (replaces Lemma L₄).** Over `L`, write `κ = ω₂^L`,
`μ = ω₃^L`, `I = ω₄^L`. Let `P` be the ground-`L` persistent-side
mixed-support stage 0 of the
[cardinal preservation note](reviews/J2-FULL-CARDINAL-PRESERVATION-NOTES.md),
with the tree slots given by Jech's forcing in the presentation of
#97 §4 (countable normal subtrees of `(ω^{<ω₁})^L` of successor height,
so the tree order is extension; FIX A of #115). Then:

1. `P` preserves all cardinals (Theorem Cardinal, reviewed).
2. Every target `S_ξ` assigned to an absent node stays stationary, and
   every target assigned to a present node is killed
   ([#97](reviews/J2-STAGE-ZERO-PRESERVATION-NOTES.md) Proposition S,
   using Proposition A of the
   [safe-endpoint note](reviews/J2-SAFE-ENDPOINT-SELECTION-NOTES.md) for
   the master condition on the low-plus-kill forcing and Theorem Q of
   the [coding-quotient note](reviews/J2-CODING-QUOTIENT-NOTES.md) for
   the rest of `P`).
3. Every finite product of distinct tree slots is Suslin (#97 §4).
4. Each block's tree and clubs are decoded from its bottom real-level
   set by fixed local names (#97 §5).

This bypasses J2's item 17a: the master condition is built only for the
low-plus-kill forcing, never for the external high side labels. The
bottom quotient (17d) is Theorems Bottom and Countable (#94), and the
canonical names for the `ω₄`-cc (17e) are Theorem N and Corollary CC of
the [normalization note](reviews/J2-NORMALIZATION-NOTES.md).

**Theorem 28 (restated 2026-12-01; proved, refereed once in #115).**
Assume Con(ZFC). Over `L`, force with the stage 0 above and then with
the length-`ω₄` finite-support ccc iteration of
[#112](reviews/J2-STAGE-ONE-ITERATION-NOTES.md): each block switches
its tree to branched or specialized as `Δ(x∗y)` dictates, adds a Cohen
real and codes the block's payload into a real by almost disjoint
coding. No Martin's Axiom iteration is used, and the model does not
satisfy MA. Then:

1. the extension satisfies `2^ℵ₀ = ℵ₄` and every real has a certificate;
2. it satisfies `σ⁽⁴⁾`, the explicit sentence of
   [#113](reviews/J2-COHERENT-CERTIFICATE-GUARD-NOTES.md) §4;
3. `ZFC + σ⁽⁴⁾ ⊢ 2^ℵ₀ ≤ ℵ₄` (#113 §5).

`σ⁽⁴⁾` is `Π²₁` (Lemma 23). It instantiates §5l's template (Proposition
26) with a three-step decoding chain (real → `ω₁` → `ω₂` → `ω₃`), a
block tag `W_α` at slot 0, and one club challenge `D` for all `n` and
`γ`. Conjoined with the `Π²₁` negation of Corollary 2's `Σ²₁` census
for `c ≤ ℵ₃`, it is a `Π²₁` route to `2^ℵ₀ = ℵ₄`. The only hypothesis
is Con(ZFC). **[paper proof, refereed once: PR #115, 0 FAILS; Lean not
used]**

**Historical record (2026-11-29 passes; superseded).**

Added 2026-11-29, fifteenth pass. Source: FFZ's Preliminary Stage
(Section 2), Props 2.2, 2.3 and 2.6 and Claim 2.7, read through a
fetched text extraction that garbles some symbols. **[read in summary]**

**How FFZ keep the unkilled sets stationary (Prop 2.3), as reported.**

- Work in `L`, where GCH holds.
- Take a chain `⟨M_i : i < ω₂⟩` of elementary submodels of size `ℵ₁`,
  closed under ω-sequences.
- Use Fodor to pick `i` with `M_i ∩ ω₂ ∈ S` such that `i` avoids every
  other kill-target indexed in `M_i`.
- Build a fusion of length `ω₁` through dense sets of `M_i`.
- The bounded closed set `⋃ q^ξ ∪ {i}` is then a condition that forces
  `i ∈ Ċ`.
- `P₀` is a product over blocks `α`, with countable support on the
  countably closed coordinates and support of size `ℵ₁` on the
  kill-coordinates. Its `ω₃`-cc is a Δ-system argument in `L` (Prop 2.6).

**A false start.** After adding `ℵ₄` Suslin trees, `2^ℵ₁ = ℵ₄`.

- Then elementary submodels of size `ℵ₂` closed under `ω₁`-sequences no
  longer exist in the extension.
- The `ω₃`-cc of the `ω₃ → ω₂` almost disjoint coding also fails there.
- Moving the kill decisions into a `<ω₂`-closed forcing does not help,
  since that forcing adds no subsets of `ω₁`, so the trees would be
  constructible.

The fix is FFZ's own design: argue in `L`, with names, block by block.

**The ℵ₄ stage 0.**

- Over `L`, for each block `α < ω₄`:
  - `K₀,α`: countably many Jech trees, with countable conditions.
  - `K_hi,α`: for `γ ∈ T_{α,k}`, kill
    `S_{ξ(α,k,γ)} ⊆ ω₃ ∩ cof(ω₂)` with closed bounded conditions of size
    `ℵ₂`. Then code the clubs into `X₂ ⊆ ω₂` through the `L`-family
    `⟨B^{(2)}_η : η < ω₃⟩`, with conditions `(s, s*)`,
    `s ∈ [ω₂]^{<ω₂}`.
  - `K_mid,α`: code `X₂` into `X₁ ⊆ ω₁` (FFZ's `K²`).
- Then take the product over `α` with mixed supports: countable on
  `K₀, K_mid` and size `ℵ₂` on `K_hi`.
- Regroup as `P_low ∗ P_hi ∗ P_mid`. Each `K_hi,α` and each `K_mid,α`
  depends only on its own block, where `2^ℵ₁ = ℵ₂` still holds.
- The localization stage `K³` is not needed: `σ⁽⁴⁾` asks for
  full-universe certificates, not `Δ¹₃` ones.

**Lemma L₄ (historical proposal; superseded by the stage-0 theorem above).** This stage 0 preserves all cardinals, keeps every tree
Suslin, and keeps every unkilled `S_ξ` stationary. **[sketch; unresolved obligations in §5p]**

*Proof sketch.*

1. **`ω₁`, CH.** `P_low` and `P_mid` are countably closed, and `P_hi` is
   forced to be `<ω₂`-closed, so no reals are added.
2. **`ω₂`.**
   - `P_low` is `ℵ₂`-cc by a Δ-system with countable supports under
     CH.
   - `P_hi` adds no `ω₁`-sequences.
   - `P_mid` is `ℵ₂`-cc under CH (FFZ).
3. **The unkilled `S ⊆ ω₃ ∩ cof(ω₂)` stay stationary.** Lift FFZ's
   Prop 2.3 by one cardinal, working entirely in `L`.
   - Take `⟨M_i : i < ω₃⟩`, with `|M_i| = ℵ₂` and `M_i^{ω₁} ⊆ M_i`.
     These exist by GCH in `L`.
   - **Choosing `i`.** The `S_ξ` cannot be pairwise disjoint, since
     `ω₃` has only `ℵ₃` disjoint stationary subsets. So use
     nonstationary pairwise intersections.
     - Enumerate the indices in `⋃_i M_i ∩ ω₄` as `⟨ξ_β : β < ω₃⟩`, so
       that `ξ_β ∈ M_i` iff `β < i` on a club.
     - The bad `i` then lie in the diagonal union
       `∇_β (S_{ξ_β} ∩ S)` of nonstationary sets.
     - That union is nonstationary, by normality of `NS_{ω₃}`. So some
       `i ∈ S` with `M_i ∩ ω₃ = i` avoids every killed target in
       `M_i`.
   - **The fusion.** Fix `p ∈ P_low` and build a fusion of length `ω₂` of
     `P_low`-names `q̇_ν` for `P_hi`-conditions.
     - At successor steps, extend so that some element of `Ċ` lands in
       `(j_ν, β_ν)`. Since `P_low` is `ℵ₂`-cc, there are at most `ℵ₁`
       possible values, so `β_ν < i` can be found in `M_i`.
     - At limit steps of length `< ω₂`, take the name for the union.
       It lies in `M_i` because `M_i` is closed under
       `ω₁`-sequences, and the whole construction happens in `L`.
     - At the end, `⋃ q̇_ν ∪ {i}` is forced to be a condition that
       forces `i ∈ Ċ`. It avoids `S_ξ` exactly because of the choice of
       `i`, and it is closed because `i` has cofinality `ω₂`.
   - `P_mid` and the later ccc stage are `ℵ₂`-cc, so for regular
     `λ ≥ ω₃` every new club contains a ground club. Stationarity
     survives them.
4. **`ω₃`.** If `cf(ω₃^L)` dropped to at most `ω₂`, a club of order type
   at most `ω₂` would have all its limit points of cofinality at most
   `ω₁`. But `P_hi` preserves cofinality `ω₂`, since it adds no
   `ω₁`-sequences, so every point of `S` still has cofinality `ω₂`.
   The club would then miss the stationary `S`, a contradiction.
5. **`ω₄` and up.** Use a Δ-system in `L`, as in FFZ Prop 2.6. Supports
   have size at most `ℵ₂` and `ℵ₃^{ℵ₂} = ℵ₃ < ℵ₄` there.
6. **Suslin trees.** Use the product genericity of FFZ Claim 2.7. Each
   block's tree is generic over the rest.

∎ **[sketch; new relative to FFZ are the diagonal-union choice of `i`,
the name-fusion of length `ω₂` over the `ℵ₂`-cc low part, and step 4]**

**Theorem 28, first form (historical; superseded by the restatement
above).** Run stage 0 above, then FFZ's ccc stage of length `ω₄`
without localization. This gives `σ⁽⁴⁾ ∧ 2^ℵ₀ = ℵ₄`. *(This form
depended on Lemma L₄ and on an MA-style ccc stage. Neither is used by
the proof now cited.)*


**Correction (sixteenth pass, 2026-11-29): step 3 has a gap, so Lemma L₄
and Theorem 28 are downgraded to open.**

- **The gap.** At the end of the length-`ω₂` fusion, `⋃ q̇_ν ∪ {i}` is
  fine on the kill coordinates. Those are closed bounded subsets of `ω₃`
  of size `ℵ₂`, and the union is still one.
- On the `ω₃ → ω₂` coding coordinates, the union fails. The fusion
  extends them cofinally, because `ω₂ ⊆ M_i`. The first parts
  `s ∈ [ω₂]^{<ω₂}` of a chain of length `ω₂` can then union to an
  unbounded subset of `ω₂`, which is not a condition.

**The tension behind it.** The `ω₃ → ω₂` coding is a product over blocks.

- It must be `<ω₂`-closed, to keep `ω₂` and add no `ω₁`-sequences.
  That needs supports of size `ℵ₁`.
- It must also be `ℵ₃`-cc, or the fusion has to avoid it, so that
  stationary subsets of `ω₃` survive.
- With `2^ℵ₁ = ℵ₄` (forced by `ℵ₄` trees, which are subsets of `ω₁`), a
  product with `ℵ₁`-supports is not `ℵ₃`-cc by the Δ-system argument,
  since `ℵ₂^{ℵ₁} = ℵ₄`.
- Countable supports restore the `ℵ₃`-cc, since `ℵ₂^{ℵ₀} = ℵ₂` under CH,
  but then only countable closure is left.

FFZ meet the same issue one level down, with `K²`'s countable `s` in an
`ω₁`-length fusion. They resolve it with an order `≤*`. The fetched text
did not show how `≤*` gives the final lower bound.

**Counting shows the devices must sit at `ω₁`, so this is not an
artefact of the presentation.** Each block needs its own countable tuple
of switchable devices. Constructible devices give at most `ℵ₂^{ℵ₀} = ℵ₂`
tuples, hence `c ≤ ℵ₂`. So for `c = ℵ_n` the devices must be `ℵ_n` new
subsets of `ω₁`, and every coding step at or above `ω₃ → ω₂` happens in
a universe with `2^ℵ₁ ≥ ℵ_n`.

- For `n = 3` the only step below the kills is `ω₂ → ω₁`. It needs only
  `ℵ₁^{ℵ₀} = ℵ₁`, which holds. That is why FFZ work at ℵ₃ and stop
  there.
- For `n ≥ 4`, at least one step needs `2^ℵ₁` small and won't get it.
  **[analysis; this is the crux of Conjecture 27]**

**Ways round, in the order to try them.**

1. Read FFZ's `≤*` in Prop 2.3 properly. If it freezes the coding
   coordinates after deciding them on a club of `M_i`, it may lift.
2. Merge the kill and the coding of each block into one poset
   `(c, s, s*)`, where `s*` is drawn from the club `c` decided so far.
   Then the fusion extends the coding part only as far as `c` reaches,
   which is below `i`.
3. ~~Replace almost disjoint coding at `ω₃ → ω₂` by killing stationary
   subsets of `ω₂ ∩ cof(ω₁)`.~~ **Dead, by counting.** Kill-coding is
   global: each `S²_η` is killed or not in `V`, so it carries `ℵ₃` bits
   in total. The top level needs `ℵ₄` clubs of `ℵ₃` bits each. Almost
   disjoint coding is *local*, since each certificate brings its own
   witness, and only local coding can carry that much. So every
   intermediate step must be local.
4. **Almost disjoint coding mod countable, with countable conditions.**
   - Conditions are `(s, s*)` with `s ∈ [ω₂]^{≤ω}` (not an initial
     segment) and `s* ∈ [Z]^{≤ω}`.
   - Extension: `t ⊇ s`, `t* ⊇ s*`, and `(t∖s) ∩ B_η = ∅` for
     `η ∈ s*`.
   - The generic `X` has `X ∩ B_η` countable iff `η ∈ Z`. Decoding stays
     first order.
   - The poset is `σ`-closed. It is `ℵ₃`-cc under CH alone: conditions
     with the same `s` are compatible, and `ℵ₂^{ℵ₀} = ℵ₂`. So its
     products with countable support are `ℵ₃`-cc however large `2^ℵ₁`
     is, and they keep every stationary subset of `ω₃`.
   - It is **not** `ℵ₂`-cc: `{({β},{η₀}) : β ∈ B_{η₀}}` is an antichain.
     So whether it keeps `ω₂` is the single open point. If it does,
     steps 2–5 of Lemma L₄ go through with this coding in place of the
     `(s,s*)`, `s ∈ [ω₂]^{<ω₂}` one, and the gap closes.
     **[open]**


**Why `n ≥ 5` is harder.** *(Historical, 2026-11-29. #117 §4 resolves
this with the intermediate-cut chain condition; refereed in J36.)* For `n = 5` there is a middle coding
`ω₃ → ω₂`, between the top kills at `ω₄` and the bottom.

- It must preserve `ω₃` and the stationarity of unkilled subsets of
  `ω₄`.
- Neither the "`ℵ₂`-cc low part" trick nor the top Δ-system covers it.
- Its own `ω₄`-cc fails once `2^ℵ₁ = ℵ₅`, because the Δ-system needs
  `ℵ₃^{ℵ₂} < ℵ₄`.

Candidate fix: treat each middle coding the way step 3 treats `P_hi`.
Run fusions of length `ω_{k}` over names for everything below level
`k`, all in `L`. Then the only chain-condition arguments needed are
`ℵ₂`-cc at the bottom and the global Δ-system at the top.

### 5n. Half of the ℵ₄ blocker is solved; the other half is located

Added 2026-11-29, seventeenth pass. In the §5m ℵ₄ stage 0, use
`ℵ₁`-supports on the coding coordinates. Three facts are needed:

- (A) `ω₁` and `ω₂` are preserved;
- (B) unkilled stationary `S ⊆ ω₃ ∩ cof(ω₂)` stay stationary;
- (C) `ω₃` is preserved.

(C) follows from (B), by step 4 of §5m.

**(A), restricted scope after J2: the higher substage only.** The following
term-forcing mechanism does not by itself cover the bottom `ω₂ → ω₁`
coding. Items 16a/17d of J2 require that bottom quotient to be factored and
checked separately. The full-stage conclusion below is conditional on
that additional argument.

- For each block, `K₀,α ∗ (K_kill,α ∗ K_code,α)` is a projection of
  `K₀,α × T_α`. Here `T_α` is the term forcing in `L` for
  `K₀,α`-names of `K_kill,α ∗ K_code,α`.
- Since `K₀,α` forces that factor to be `<ω₂`-closed, `T_α` is
  `<ω₂`-closed in `L`.
- So `P₀` is a projection of `(∏ K₀,α) × (∏ T_α)` in `L`, with the same
  supports. The left factor is `ℵ₂`-cc under CH. The right factor is
  `<ω₂`-closed, since supports of size at most `ℵ₂` survive chains of
  length `<ω₂`.
- Easton's lemma in `L`: the right factor adds no `ω₁`-sequences over
  `L^{∏K₀}`, and the left factor is `ℵ₂`-cc. So the product keeps `ω₁`
  and `ω₂`, and so does its projection `P₀`.
- This never uses `2^ℵ₁`. That was the worry in §5m, so the
  `ℵ₁`-support coding is fine for `ω₂`.

**(B) remains a blocker for the actual construction.** The missing bottom
quotient in (A) is a separate obligation. The pieces available are these:

- `ℵ₃`-cc of the coding part over `L[G_low][G_kill]` would give (B).
  It fails: the `ω₁`-pattern antichain of §6 has size `2^ℵ₁ = ℵ₄`.
- A fusion of length `ω₂` in `L` would give (B), on either `P₀` or the
  product above. It fails on the coding coordinates, because the
  final union is unbounded in `ω₂` (§5m).
- Stationarity in the bigger product model would suffice, since it
  implies stationarity in `L^{P₀}`. The fusion problem is the same
  there.

So the question is exactly this:

> **Question 29.** In `L`, let `Q` be a `<ω₂`-closed poset, a product
> with `ℵ₁`-supports of block posets, each of size `ℵ₂`. Let `R` be
> `ℵ₂`-cc. Does `R × Q` keep every stationary subset of
> `ω₃ ∩ cof(ω₂)` that the kill part leaves alone?

`ω₂`-distributivity alone does not give this. A `<ω₃`-strategically
closed `Q` would. The coding posets are not, as they stand.

**J2 disposition (item 16b):** the literal ground-product question above
has a positive answer under its small-block hypotheses. The actual higher
coding blocks have density at least `ℵ₃`, so this does not settle their
stationarity preservation. The unchanged coding poset also cannot have
the stronger strategic closure convention implying `<ω₃`-distributivity,
since it adds a subset of `ω₂`. This is not an impossibility result for
every alternative construction; see the pinned report for the arguments.

**A shortcut that fails, recorded so it is not retried.** One could try
to record each tree twice: kill `S_γ` for `γ ∈ T` and `S'_γ` for
`γ ∉ T`. Then the certificate's `T'` is pinned by *universal* clauses
alone:

- `γ ∈ T' ⇒ S'_γ` is stationary;
- `γ ∉ T' ⇒ S_γ` is stationary.

That would remove the whole coding chain above `ω₁`. It works in the
intended model. It fails in an arbitrary model of the sentence, which
is where injectivity has to be proved:

- Where both `S_γ` and `S'_γ` are stationary, the certificates may
  differ.
- With "special needs `T' ⊇ K`" and "branch needs `T' ⊆ G`"
  (`K ⊆ G`), the monotonicity runs the wrong way for a contradiction.
- Forcing "one of each pair is killed" is `∀γ ∃ club`, which is `Π²₂`.

So one existential at the top level is unavoidable, and with it the
coding chain.

**A device that avoids the issue, and why it is not yet enough.**

- Record trees by **branching** constructible `ω₃`-Suslin trees `U_ξ`
  instead of killing `S_ξ`. `L` has `ℵ₄` of them, from `◊` at
  `ω₃ ∩ cof(ω₂)`.
- Branching is `ω₃`-cc. It survives the `ℵ₂`-Knaster tree stage,
  since `ℵ₂`-Knaster × `ω₃`-cc is `ω₃`-cc.
- The certificate for "`U_ξ` has a branch" is a set of size `ℵ₃`,
  coded down as before. "No branch" is the `Π` clause.
- The cost: branching `ℵ₄` trees at once needs a product. A product of
  Suslin forcings is `ω₃`-cc only for a free family and small
  supports. Finite supports add Cohen reals, which break the CH that
  the `ω₂ → ω₁` coding needs.
- So this trades (B) for a freeness-and-support problem. **[open]**

### 5o. Frozen pass 1 of 3: moving the kill sets to cofinality ω₁

Added 2026-11-29, under the frozen scope (`CH-PRICE-CHECKLIST.md`).

**The idea.** The fusion union failed because the reflecting model
`M_i` had size `ℵ₂`, so `ω₂ ⊆ M_i` and the coding coordinates
`s ⊆ ω₂` could climb all the way up. So use models of size `ℵ₁`.

- **Kill sets.** Take the kill sets `S_ξ ⊆ ω₃ ∩ cof(ω₁)` instead of
  `cof(ω₂)`. `L` still has `ℵ₄` of them, with nonstationary pairwise
  intersections. Reserve `R = S₀` and never kill it.
- **Kill poset.** It becomes only countably closed. This is exactly
  FFZ's `K¹`, one cardinal up.
- **Fusions.** Every fusion now has length `ω₁` and runs over
  `M ≺ H(θ)^L` with `|M| = ℵ₁` and `M^ω ⊆ M`. Let `δ = M ∩ ω₂` and
  `i = sup(M ∩ ω₃)`, so `cf i = ω₁`.

**What this gains.** **[sketch]**

1. **The coding coordinates are now bounded.** Every coding condition in
   `M` has `s ⊆ δ < ω₂`, so the final union of an `ω₁`-chain has
   `s ⊆ δ` of size `ℵ₁` and `s*` of size `ℵ₁`. That is a condition.
   This was the §5m gap.
2. **Choosing `i`.** Use the diagonal-union argument of §5m, with
   `ℵ₁` indices per model. It picks `i ∈ S` (or `i ∈ R`) avoiding
   every killed `S_ξ` indexed in `M`. The kill coordinates then take
   `⋃ ∪ {i}` as their final condition.
3. **The low part needs no bound.** `P_low` is `ℵ₂`-cc and
   `ω₁ ⊆ M`, so every condition is `(M, P_low)`-generic, and the
   values forced at each step lie in `M ∩ ω₃ ⊆ i`. Choosing the
   targets `j_ν` cofinal in `i` makes `i` a limit point of `Ċ`.
4. **One argument gives three conclusions.**
   - Unkilled `S` stay stationary.
   - With `i ∈ R`, no `ω₁`-sequences are added (`ω₂`-distributivity
     of the kill and coding part), so `ω₂` is kept.
   - `ω₃` is kept by the cofinality argument of §5m.

**The new sticking point: where the union lives.** The coding poset of
block `α` was defined in the block model `B_α = L[G_{low,α}][G_{kill,α}]`.

- The union in step 1 is computed along a fusion. That fusion depends on
  other blocks' generics, through deciding `Ċ`. So the union is in `W`,
  but maybe not in `B_α`.
- **Option 1: define the coding posets in `W`.** Then the unions are
  conditions. But `ω₄` must still be kept, and the Δ-system needs
  `ℵ₃^{ℵ₁} < ℵ₄`, while `ℵ₃^{ℵ₁} = 2^{ℵ₁} = ℵ₄` in `W`.
- **Option 2: keep them block-local.** Then `ω₄`-cc holds by a Δ-system
  in `L`, as in FFZ, but the fusion union may fall outside `B_α`.

**Question 29′ (sharpened Question 29).** Can the coding poset of each
block be chosen so that both of these hold?

- (i) Unions of `ω₁`-chains built in `W` remain conditions.
- (ii) The whole product is `ω₄`-cc over `L`.

One candidate: conditions `(s, s*)` with `s ∈ W` but `s*` and the order
`B_α`-local, restricted to `s` in the `L`-hull of the block's own names.
Pass 2 tests this, or else the Suslin-branching device. **[open]**

### 5p. Frozen pass 2 of 3: frozen coding removes the union gap; amalgamation remains open

**Current status (2026-12-01):** superseded. The obstacles listed in the
next paragraph are all closed by the route of §5m (stage-0 theorem and
restated Theorem 28): 17a is bypassed by building the master condition
only for the low-plus-kill forcing (Proposition A) and reaching the full
stage through Theorem Q; 17d is Theorems Bottom and Countable (#94); 17e
is Theorem N and Corollary CC. See the
[#115 report](reviews/reports/J2-ALEPH4-CHAIN-PR97-112-113.md). The
frozen-coding sketch below is kept as the research record.

*Status after J2 (2026-11-30, historical):* the frozen-coordinate lower bounds and the
diagonal endpoint choice are supported by items 17b/17c of the report.
The inference in step 2 that sequence closure makes arbitrary higher-coding
restrictions internal is not justified (17a). The master condition,
stationarity and ensuing `ω₃` argument therefore remain conditional.
Step 1 needs the separate bottom quotient (17d), and step 3 needs a dense
canonical-name presentation (17e). The numbered sketch is retained below
to identify these obligations; no proposed repair is implemented here.

Added 2026-11-29. Source: FFZ §2, the definition of `≤*`, Prop 2.3 and
Claims 2.4–2.5, read through a fetched text extraction. A few symbols
are garbled, notably the Fodor choice "`i ∉ S_β`". **[read in summary]**

**FFZ's device.** Write `supp_ω(p)` for the countable-support
coordinates of `p` and `supp_{ω₁}(p)` for its kill coordinates.

- **The order.** FFZ define `q ≤* p` iff `q ≤ p`,
  `supp_ω(q) = supp_ω(p)`, and `q` agrees with `p` on every
  countable-support coordinate. These are the trees `K₀`, the coding
  `K²` and the localization `K³`.
- **The fusion.** Only the kill coordinates are extended, and they are
  `K₀,α`-names. The fusion is a `≤*`-decreasing sequence of length
  `ω₁`, inside `M_i`, through the `≤*`-dense sets of `M_i`. The final
  `q` takes the kill coordinates to be names for `⋃_ξ q^ξ ∪ {i}` and
  leaves everything else as in `p`.
- **Genericity (Claim 2.5).** Genericity comes from amalgamation, not
  fusion. For `r ≤ q` and dense `E ∈ M_i`, a `≤*`-dense set `O ∈ M_i`
  supplies `z ∈ E ∩ M_i`. Then `y` is formed from `z`'s
  countable-support part inside `M_i`, `r`'s part outside it, and `r`'s
  kill part, and `y ≤ r, z`.
- **The answer to the §5m gap.** The coding coordinates are **never
  extended along the fusion**. So no union of coding conditions is ever
  needed. This removes Question 29′'s union requirement from this route,
  but J2 leaves the intended stationarity/amalgamation question open.

**Lifting to ℵ₄.** The stage 0 is the one of §5m, with kill sets
`S_ξ ⊆ ω₃ ∩ cof(ω₂)`. Coding coordinates carry support of size `ℵ₁` and
are frozen under `≤*`.

1. **`ω₁`, `ω₂`.** These follow by term forcing plus Easton (§5n (A)).
   The kill posets are `<ω₂`-closed because `S_ξ ⊆ cof(ω₂)`, and the
   coding term forcings are `<ω₂`-closed with `ℵ₁` supports.
2. **`ω₃`, and unkilled `S` stay stationary.**
   - Run FFZ's Prop 2.3 one cardinal up. Take `|M_i| = ℵ₂`,
     `M_i^{ω₁} ⊆ M_i` (GCH in `L`), `M_i ∩ ω₃ = i ∈ S`, with `i` chosen
     by the diagonal union of §5m.
   - The fusion is `≤*`-decreasing, of length `ω₂`. At limits of
     cofinality `ω₁`, the kill unions have supremum of cofinality `ω₁`,
     which is not in any `S_ξ`, so they are conditions. The final step
     adds `i`.
   - Claim 2.5's amalgamation, with supports of size `ℵ₁` and
     `M_i^{ω₁} ⊆ M_i`, makes `q` an `(M_i, P₀)`-generic condition that
     forces `i ∈ Ċ`.
   - `ω₃` is not collapsed. If `ḟ : ω₂ → ω₃` is in `M_i`, the generic
     condition forces `ran ḟ ⊆ M_i[G] ∩ ω₃ = i`.
3. **`ω₄` and up.** This is the Δ-system in `L` with block-local names,
   as in FFZ Prop 2.6. Supports have size at most `ℵ₂`, and values on
   the root are block-local names, of which there are at most `ℵ₃` in
   `L`.
4. **The trees stay Suslin.** This is FFZ Claim 2.7, unchanged.

**Lemma L₄ was not restored by this sketch** (J2, 2026-11-30). *Since
2026-12-01 Theorem 28 no longer depends on L₄ or on this sketch: see
§5m.* J2 validates the frozen-fusion
limits and diagonal choice with their bookkeeping, but does not obtain the
internal restriction/amalgamation needed for genericity. In particular,
`r↾K ∈ M_i` does not follow from sequence closure when higher-coding side
labels may lie outside `M_i`. The missing bottom quotient and canonical-name
presentation are separate obligations. No impossibility theorem for an
aleph-four route is asserted.

The §5o detour (kill sets at `cof(ω₁)`) is not needed. It is kept as an
alternative.

## 6. Review status after J2, J5, the J2 follow-up (#115) and J36

**Where the definability price stands.** Here "route" means a consistent
axiom that implies the statement, and "price" is the lowest
definability class containing one.

| Value of `2^ℵ₀` | Cheapest route class | At strength | Status |
|---|---|---|---|
| ℵ₁ (CH) | `Π¹₃`, or `Σ²₁` with large cardinals | ZFC | Theorems 1, 4 [proved] |
| > ℵ₁ (¬CH) | `Π²₁`, and never `Σ²₁` | ZFC | Theorem 1 [proved] |
| ℵ₂ | `Π²₁` | ZFC | Theorem 24 uses the Fischer–Friedman iteration lemmas and the constructible code above. Theorem 22 from BPFA [proved]. |
| ℵ₃ | `Π²₁` | ZFC | Theorem 25 uses the FFZ construction, its ambient preservation theorem and the constructible code above. |
| ℵ₄ | `Π²₁` | ZFC | Theorem 28 (restated in §5m): #97 stage 0, #112 ccc iteration (no MA), #113's explicit sentence `σ⁽⁴⁾`. [paper proof, refereed once in #115, 0 FAILS] |
| ℵ_n, `n ≥ 5` | `Π²₁` | ZFC | #117: stage 0 at every intermediate cut, #112 and #113 generalized, sentence σ⁽ⁿ⁾ written out in its §8a. Question 30 answered yes for each finite `n`. [paper proof, refereed once in J36, 0 FAILS] |
| ℵ_ω | none | — | impossible in ZFC: König gives `cf(2^ℵ₀) > ω` |

**Question 30 is answered (2026-12-01): yes, for each finite `n`.**
#117 proves it and J36 refereed it once (0 FAILS). The reusable method
is to count antichains in a *ground* auxiliary poset of omitted stems at
each intermediate cut and move its chain condition through Easton's
lemma (part (i)) and the closed term forcing. This replaces the
"Easton's lemma at the bottom" idea in the statement below, which is
kept as the record. The next case on this line is ℵ_{ω+1} (#121, a
coding step only, queue row J37). The original question was:

> **Question 30.** For `n ≥ 5`, does FFZ's stage 0, lifted to
> `ω_{n−1}`, preserve cardinals and the unkilled stationary sets?
>
> The stage has `ℵ_n` Jech trees, kills of constructible stationary
> subsets of `ω_{n−1} ∩ cof(ω_{n−2})`, and an almost disjoint coding
> chain `ω_{n−1} → ⋯ → ω₁` with every coding coordinate frozen under
> `≤*`.
>
> The new feature for `n ≥ 5` is a middle coding `ω_k → ω_{k−1}` with
> `3 ≤ k ≤ n−2`. The intended route uses Easton's lemma (§5n (A)) at the
> bottom and a master-condition argument at the top. At `n=4` the
> template of §5m (Theorem Cardinal, Proposition S, Theorem Q) settles
> the bottom quotient and the amalgamation; the open point for `n ≥ 5` is
> the extra middle coding layer.

**Verdict on the original question.** Pricing CH against ¬CH gives a
real asymmetry, but only at the first level. Only the value ℵ₁ has a
`Σ²₁` route. The ℵ₂ and ℵ₃ arguments incorporate the coding and
preservation repairs from J5. Exact literature priority for the
`Π²₁` consequences remains unchecked. **ℵ₄ is now an established
example:** Theorem 28 extends the `Π²₁` price at ZFC strength to ℵ₄
(paper proof, refereed once in #115). So the values ℵ₂, ℵ₃ and ℵ₄ all
cost `Π²₁` at ZFC strength, and so does every finite ℵ_n (#117,
refereed once in J36). The suggested asymmetry favours CH
only because CH is the *least* value. It gives no cost argument for the
forcing axioms' ℵ₂ over larger values, and none against them. §4 gives
the naturalness discussion, which this does not change.

**Hand-off.** The referee brief is
a working file (not released),
items 1–17. The decisive items are 12 (Theorem 24), 13 (Theorem 25),
16 (§5n) and 17 (§5p, Lemma L₄). The ℵ₄ chain (#97, #112, #113) was
refereed in [#115](reviews/reports/J2-ALEPH4-CHAIN-PR97-112-113.md),
and the finite ℵ_n route (#117) in
[J36](reviews/reports/J36-finite-aleph-quotient.md).

**Smaller items.**

1. Count `∀Y Constr(Y)` in second-order arithmetic. That gives the symbol
   price of the cheapest second-order route to CH, against no route at all
   for ¬CH. It is the same count as `ρ` in `AXIOMS-THAT-DECIDE-CH.md` §7.4.
2. Count `◊` or `V = L` in Rayo's language to compare with `MA*_{ℵ₁}`'s
   1,218 symbols (§1, point 3).
3. A single formula, with `n` as a variable, naming the index of the
   continuum (§1, point 4).
