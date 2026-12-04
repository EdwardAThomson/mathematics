# Sketch notes on the Continuum Hypothesis

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](README.md).

Written 2026-11-27, a working draft. It starts from a quote claiming that
resolving CH would "break what you used to prove the locks were broken",
and answers several follow-up questions. These notes collect the
answers, correct what the first informal answers got wrong, and say where CH sits
on our ladder. The ladder placement itself is in
`LARGE-CARDINALS-AND-THE-LADDER.md` §2.4; this note does not repeat it.

Tags as elsewhere: **[classical]** a published result we cite (from memory
unless a source is named), **[paper]** argued here and not independently
checked, **[open]** nobody knows, **[opinion]** a judgement call.

## 0. In plain language

- **What CH says.** The whole numbers are the smallest infinity, ℵ₀. The
  reals ("the continuum", same thing) are strictly bigger, of size 2^ℵ₀
  (Cantor). CH says nothing fits in between: every infinite set of reals is
  either countable or as big as all the reals. Equivalently 2^ℵ₀ = ℵ₁.
- **It is independent of ZFC.** Gödel (1938) showed ZFC cannot refute it,
  Cohen (1963) showed ZFC cannot prove it. **[classical]**
- **The quote is half right.** A proof of CH or ¬CH *from ZFC alone* would
  indeed make ZFC inconsistent. But nobody is trying to do that. "Resolving
  CH" means finding new, well-motivated axioms that decide it, and that
  breaks nothing.
- **CH cannot touch P vs NP, or any statement about whole numbers.** Adding
  CH or ¬CH to ZFC proves no new arithmetic theorems (§2). So even the
  framing "CH vs P = NP" compares two different kinds of question.
- **Current lean [opinion]:** moderately towards 2^ℵ₀ = ℵ₂ (¬CH), with
  Woodin's Ultimate L programme as the serious case for CH, and Hamkins's
  multiverse as the view that there is no single answer.

## 1. The quote, claim by claim

> "CH is undecidable from standard axioms (Gödel …, Cohen …)"

Correct. Both proofs are relative consistency results, and both are
finitary: from a contradiction in ZFC+CH (or ZFC+¬CH) one can effectively
extract a contradiction in ZFC. **[classical]**

> "A proof either way means the axioms themselves are inconsistent"

Correct *if* "a proof" means a proof in ZFC. That follows from the
relative consistency results. But it is beside the point, because the
programmes that aim to decide CH all add axioms (§3).

> "from there you can prove anything, including P = NP and P ≠ NP"

True of an inconsistent ZFC, but not damaging in the way suggested. The
"locks" (the results of complexity theory and cryptography) are proved in
weak arithmetic, far below ZFC. An inconsistency in ZFC would be a
finite object, a proof of 0 = 1. It would show which axioms clash, and the
weak-arithmetic proofs would survive. **[paper]**

> "Resolution breaks what you used to prove the locks were broken"

Wrong, for two reasons. A resolution by new axioms is consistent with
everything ZFC proves (assuming ZFC is consistent). And CH is
*arithmetically conservative* over ZFC (§2), so no resolution can change
anything about P vs NP.

## 2. Why CH cannot reach arithmetic

If ZFC + CH proves an arithmetic sentence φ, then ZFC proves φ. The same
holds for ZFC + ¬CH. **[classical]**

- *CH side.* CH holds in Gödel's constructible universe L, and arithmetic
  sentences have the same truth value in L as in V, because L has the same
  whole numbers. So any arithmetic consequence of ZFC + CH is already a
  consequence of ZFC.
- *¬CH side.* Cohen forcing makes ¬CH true in an extension of any universe,
  and forcing does not add whole numbers, so it does not change arithmetic
  truth either.

This is stronger than "P vs NP is arithmetical, CH isn't". P ≠ NP is a
`Π₂` arithmetic sentence, so it has the same truth value in every universe
of sets, and its provability in ZFC is unaffected by adding CH or ¬CH. The
same goes for every Busy Beaver value ZFC can certify.

**Ladder consequence [paper].** On the `ASSUMPTION-COST-SCALE.md` axes, CH
and ¬CH cost nothing: both are equiconsistent with ZFC, and neither moves
the ordinal coordinate (provably total functions). They do change which
*set-theoretic* formulas a theory can prove name a number (ZFC + CH proves
"x = 1 if CH, else 0" names 1), but not the growth class of provable
naming, which is Busy Beaver class for every such theory. Where CH does
matter is the third-order rungs, whose naming relation depends on it
(`LARGE-CARDINALS-AND-THE-LADDER.md` §2.4).

## 3. Ways CH might be decided

**Large cardinals do not decide it.** CH can be switched on or off by small
forcing, which preserves all the standard large cardinals. **[classical:
Lévy–Solovay 1967]** So CH is "horizontal": it sits beside the consistency
strength ladder rather than on it. This is the main structural fact.

**Forcing axioms give ℵ₂.**
- PFA and Martin's Maximum (MM) each imply 2^ℵ₀ = ℵ₂. **[classical: MM,
  Foreman–Magidor–Shelah 1988; PFA, Todorcevic and Veličković]**
- Informally they say the universe is "saturated": certain objects that a
  well-behaved forcing could add already exist. Precisely, MM says that for
  every forcing that preserves stationary subsets of ω₁, filters meeting
  any ℵ₁ dense sets exist.
- The known consistency proofs need a supercompact cardinal, so on our
  cost scale they charge a large cardinal even though the decisive axiom
  is not itself one.

**Woodin's (\*) gives ℵ₂.** (\*) comes from Woodin's `ℙ_max` work (book 1999;
the Notices articles arguing against CH are from 2001). It makes the theory
of `H(ω₂)`, the sets of size at most ℵ₁, as complete as current methods
allow, and it implies 2^ℵ₀ = ℵ₂. **[classical]**

**Asperó–Schindler.** MM⁺⁺ implies (\*). [arXiv 1906.10213, 2019; Annals of
Mathematics 193(3), 2021](https://annals.math.princeton.edu/2021/193-3/p03).
**[classical]** So the forcing-axiom line and the (\*) line agree.

**Ultimate L gives CH.** Since around 2010 Woodin has pursued a canonical
inner model, "Ultimate L", meant to accommodate every large cardinal
(including supercompacts). The axiom V = Ultimate L implies CH. Whether
such a model exists rests on the Ultimate L Conjecture, which is
**[open]**. If it holds, CH gets a strong argument: the axiom would be
compatible with all large cardinals, while forcing axioms like MM fail in
it.

**Freiling's darts.** Freiling's axiom of symmetry is equivalent to ¬CH
(Sierpiński's earlier result, Freiling's 1986 argument). It is an
intuitive argument, not a technical one, and its probabilistic reasoning
about non-measurable sets is disputed. **[classical]**

**The multiverse view.** Hamkins argues there are many legitimate universes
of sets, CH holds in some and fails in others, and there is no further fact
to find, much as with the parallel postulate. **[classical]**

## 4. If ZFC were inconsistent

Summary of the informal answer, with corrections.

1. *Drop or weaken an axiom.* The usual suspects are Replacement and Power
   Set. Zermelo set theory, or the weaker Mac Lane set theory (Zermelo with
   bounded Separation), still supports nearly all ordinary analysis,
   algebra and number theory. What goes is the large infinite towers, such
   as ℵ_ω and long transfinite recursions.
2. *Restrict Separation:* Kripke–Platek set theory, predicative systems.
3. *Second-order arithmetic.* Reverse mathematics finds that most classical
   theorems are provable in RCA₀ or are equivalent to one of WKL₀, ACA₀,
   ATR₀, Π¹₁-CA₀. All far below ZFC.
4. *Other foundations.* Type theory and univalent foundations, or ETCS.

Peano arithmetic, finite mathematics, P vs NP as a question, and the
weak-arithmetic parts of this project (polylog ladder, naming depth) would
survive. The higher-rung theory labels would need re-checking.

The closest precedent is Frege's system and Russell's paradox (1902):
mathematics found the bad axiom and went on.

## 4a. ETCS, Replacement, and the ladder

**Replacement.** The axiom (schema) of Replacement says: if `A` is a set
and a rule, given by a formula, assigns a set to each element of `A`, then
the outputs together form a set. It is the "F" in ZF (Fraenkel and Skolem,
1922). Without it you cannot prove that `{ω, P(ω), P(P(ω)), …}` is a set,
that ℵ_ω exists, or that transfinite recursions along long ordinals produce
sets. `V_{ω+ω}` satisfies Zermelo set theory, and it has none of these.
**[classical]** Most ordinary mathematics never uses Replacement. Some
results provably need it, for instance Borel determinacy (Friedman 1971;
Martin 1975). **[classical]**

**ETCS.** Lawvere's Elementary Theory of the Category of Sets (1964) axiomatises
sets through functions rather than membership: sets are objects, functions are
arrows, and an element of `A` is an arrow `1 → A`. Its axioms say the
category is a well-pointed topos with a natural numbers object and choice.
It is equiconsistent with Mac Lane set theory (Zermelo with bounded
Separation, plus choice), which lacks Replacement. ETCS with a Replacement
axiom added is equiconsistent with ZFC. **[classical]**

**Where the ladder work bears on it.**

1. *Rung 1 does not see the foundation.* The largest number a sound theory
   can provably name in `n` symbols grows like Busy Beaver for every theory
   strong enough to check computations, PA, ETCS and ZFC with large
   cardinals alike; changing theory shifts the input by about `n log n`.
   **[Lean]** (`LARGE-CARDINALS-AND-THE-LADDER.md` §2.2.) So swapping ZFC for
   ETCS changes nothing at rung 1.
2. *Rung 0 is where a weaker foundation costs.* ETCS proves fewer
   computable functions total than ZFC does. A rung-0 scheme whose termination proof needs Replacement would move
   up on the ordinal coordinate of `ASSUMPTION-COST-SCALE.md`. I expect this
   to be rare for the standard schemes (Goodstein, TREE, BMS, Loader), whose
   known termination proofs are far below Zermelo strength.
   **[expected; not checked scheme by scheme]**
3. *Rayo's rung depends only on mutual interpretation.* Two rulebooks that
   can each describe the other differ by at most a fixed overhead
   (`THE-LADDER.md`). ETCS + Replacement and ZFC interpret each other, so
   Rayo-style naming over either is the same function up to a constant.
   Plain ETCS describes a smaller universe (Zermelo-sized, like `V_{ω+ω}`),
   so Rayo-style naming over it sits lower. **[paper]** How much lower is
   worked out in `ZERMELO-UNIVERSE-NAMING.md`: above all finite-order
   arithmetic rungs and a long ladder of truth steps over them, below Rayo.

This is also the content of the "replace ZFC" answer in ladder terms: the
results in weak arithmetic survive any change of foundation, and only the
theory labels above rung 1 would need moving.

## 4b. Is Cantor's notion of size the right one?

Short version: the core result is
not in doubt, but "size = one-to-one pairing" is one choice among several,
and the most serious caveat is exactly what makes CH independent.

**Background.** `P(ℕ)`, the reals, and the interval `(0,1)` all have size
2^ℵ₀: subsets of ℕ are 0/1 sequences, i.e. binary expansions, and
`x ↦ x/(1+|x|)` squashes the line into an interval; Cantor–Schröder–Bernstein
absorbs the countably many double expansions. **[classical]** These are
bijections, isomorphisms of bare sets only: no bijection preserves the order,
the addition (symmetric difference on `P(ℕ)` vs `+` on ℝ), or the topology
(Cantor space is totally disconnected, ℝ is connected). CH is not this
fact; it asks whether 2^ℵ₀ = ℵ₁.

**Why "nothing in between" is plausible.** Every closed set of reals
(Cantor–Bendixson), every Borel set, and every analytic set (Alexandrov,
Hausdorff, Suslin) is countable or contains a perfect set, so has size
2^ℵ₀. **[classical]** A counterexample to CH must be a set with no simple
definition, built with choice. With infinitely many Woodin cardinals, projective
determinacy holds (`LARGE-CARDINALS-AND-THE-LADDER.md` §2.3) and implies the
perfect set property for all projective sets, so
"CH for every definable set" is the large-cardinal answer, while CH for
arbitrary sets stays open (Lévy–Solovay). **[classical]**

**The diagonal argument is robust.** No function from ℕ onto ℝ exists; the
proof is constructively valid (no choice, no excluded middle). **[classical]**

**Rival notions of size.**
- *Numerosities* (Benci, Di Nasso, 2000s) keep Euclid's "the whole is greater
  than the part", so the even numbers are smaller than ℕ. Consistent, but
  they depend on a non-canonical choice (an ultrafilter), so there is no
  unique answer. **[classical]**
- *Measure, density, dimension* distinguish sets Cantor's notion identifies
  (the Cantor set has size 2^ℵ₀ and length 0). They refine size rather than
  replace it.
- *Skolem's paradox* (1922): if ZFC is consistent it has a countable model,
  in which ℝ is "uncountable" only because the counting bijection is missing
  from the model. Cardinality is relative to the universe. This is the
  deepest sense in which Cantor's sizes are imperfect, and it is the same
  phenomenon forcing exploits to make CH true or false. **[classical]**
- *Predicativism* (Weyl) and some constructivists deny that `P(ℕ)` is a
  completed totality, so 2^ℵ₀ is not a definite size and CH has no
  determinate answer. **[classical]**

**Ladder reading [paper].** The size of the continuum depends on how much of
the universe of sets is taken as given, as a naming rule's reach depends on
how much truth it takes as given. Definable sets of reals behave (the rungs
that large cardinals make definite); arbitrary sets do not (the third-order
rungs, where CH lives).

## 5. Corrections to the informal answers

- **Two "independent" lines.** The answer called forcing axioms and (\*)
  independent evidence. They are separate programmes, but (\*) was itself
  designed as a maximality principle in a similar spirit, and both are
  Woodin-adjacent. "Two programmes that now agree" is fairer than
  "independent".
- **Date of (\*).** "Woodin's earlier work in the 2000s" should be late
  1990s (the `ℙ_max` book is 1999), with the anti-CH articles in 2001.
- **MM gloss.** "Anything that could consistently exist does exist" is too
  strong; the precise statement is the one in §3.
- **ETCS strength.** ETCS is equiconsistent with bounded Zermelo with choice
  (Mac Lane set theory), which is weaker than Zermelo, not "roughly
  Zermelo-strength".
- **Reverse maths.** "Most need only WKL₀" overstates it. The accurate
  claim is that most classical theorems sit at one of the five standard
  levels, and many at or below ACA₀.
- **Gentzen.** His proof of Con(PA) uses induction up to ε₀, so it gives PA
  a footing relative to a principle many find more evident, not an
  absolute one.
- **Missing point.** The informal answers did not mention Lévy–Solovay or
  arithmetical conservativity (§2, §3). Those are the two cleanest reasons
  the quote's conclusion fails.

## 6. Follow-ups

- Done: naming over the Replacement-free universe,
  `ZERMELO-UNIVERSE-NAMING.md`.
- Done: an explicit CH-dependent naming formula (1,147 symbols) and bounds
  on how far forcing CH either way moves a naming function,
  `CH-AND-NAMING.md`.
- A short table placing PFA, MM⁺⁺, (\*) and V = Ultimate L on the
  `ASSUMPTION-COST-SCALE.md` axes (consistency cost vs what they decide).
