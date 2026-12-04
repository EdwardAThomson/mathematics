# Two notions of size, and why CH is hard

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](README.md).

**Position note.** Written 2026-11-30. This note argues that *CH is hard because Cantor's notion of size is imposed
on us, and it is not the only correct notion of size.* It states
that view, says which parts of it are theorems and which are philosophy,
and links it to the project's numerosity results.

No new mathematics is proved here. Every mathematical claim points to the
note where it is argued. Tags: **[proved here-in-project]** means argued in
a project note and self-checked only, which is the project's **[paper]**
status. **[classical]** means standard. **[source]** means the citation was
checked on 2026-11-30. **[philosophy]** means a position, not a theorem.

## 1. The two scales

**Cantor's scale (cardinality).** Two sets have the same size iff there is
a bijection between them. This scale is coarse. `ℕ`, the even numbers,
`ℕ × ℕ` and `ℚ` all have size `ℵ₀`. `𝒫(ℕ)`, `𝒫(ℕ)` minus one element, and
`ℝ` all have size `2^ℵ₀`. Removing one element from an infinite set never
changes its cardinality (the Hilbert's-hotel shift). The scale is also
*label-invariant*: renaming the elements of a set cannot change its size.
**[classical]**

**The part–whole scale (numerosity).** Keep Euclid's common notion "the
whole is greater than the part": if `A ⊊ B` then `size(A) < size(B)`.
Benci and Di Nasso built a consistent theory of such sizes, called
*numerosities*. The values live in a non-Archimedean ordered ring, so
they behave like (non-standard) numbers and are linearly ordered.
Removing one element makes a set smaller by exactly 1, whichever element
you remove. This scale is very fine. It splits each cardinal into a huge
spread of distinct sizes. (Construction: count `A ∩ F` over finite sets
`F` and let an ultrafilter take the limit. `NUMEROSITY-AND-CH.md` §1.)
**[classical]**

So "size" has at least two honest meanings, and they answer different
questions. Cardinality answers "can these two sets be matched one to
one?". Numerosity answers "is one of these sets a proper part of the
other, and by how much?".

## 2. CH on each scale

**On Cantor's scale CH is independent.** CH says no set of reals has a
cardinality strictly between `ℵ₀` and `2^ℵ₀`. ZFC proves neither CH nor
its negation (Gödel 1938, Cohen 1963). **[classical]**

**On the part–whole scale the CH analogue is trivially false.** Take any
irrational `x`. Then `ℕ ⊊ ℕ ∪ {x} ⊊ ℝ`, so under *every* numerosity

  `num(ℕ) < num(ℕ ∪ {x}) < num(ℝ)`.

There are sizes in between, in every universe and for every choice of
numerosity. The statement "no size strictly between `ℕ` and `ℝ`" is not
independent. It is false, for a trivial reason. **[proved here-in-project:
`NUMEROSITY-AND-CH.md` §3.1]**

This is the sense in which the thesis gives "a resolution of sorts". On a
fine enough scale, in-between sizes are everywhere, and the question stops
being deep. CH is hard only on Cantor's scale. That scale is so coarse that
"in between" has to mean a whole new cardinal.

**The part–whole scale does not settle Cantor's CH either.** Asking for
numerosity to *refine* cardinality (`|X| < |Y| ⇒ num(X) < num(Y)`) just
re-asks CH about how numerosity values group into cardinality classes.
**[proved here-in-project: §3.1]** So the two questions really are
different questions. Moving to the fine scale replaces CH with an easy
question. It does not answer CH.

## 3. What the fine scale costs

The thesis needs the part–whole notion to be a genuine rival, so its
costs matter. The project has priced them (`NUMEROSITY-AND-CH.md` §2).

- **Consistency: free.** ZFC proves numerosities exist. **[proved
  here-in-project, from classical ingredients]**
- **Choice: real.** Every numerosity on `𝒫(ℕ)` yields a set of reals
  without the Baire property (Theorem 1). So ZF + DC alone cannot prove a
  numerosity exists. **[proved here-in-project]**
- **Canonicity: none.** Cardinality is a single, fixed notion.
  Numerosity is a *family* of notions, one for each ultrafilter. What all
  numerosities agree on is thin. On subsets of `ℕ` they agree only on
  eventual domination of counting functions (Prop. 4). For sets of reals
  they agree only on finite bookkeeping (Prop. 6). They do not even agree
  on whether the rationals are fewer than the irrationals, or whether the
  evens and the odds are the same size. **[proved here-in-project]**
- **Nameability: depends on the universe.** In `L` there is a numerosity
  with a short (`Δ¹₂`) definition. After adding `ℵ₁` Cohen reals, or
  random reals, to `L` there is none. Under large cardinals (PD) none is
  even projective. **[proved here-in-project from classical ingredients:
  Theorem 3]**

This last point is the main cost, and it is the strongest objection to
calling part–whole the "correct" notion. In most universes set theorists
study, you cannot write down *which* part–whole size you mean. Parker
(2013) argues on these grounds that part–whole sizes for infinite sets are
arbitrary. The project's Props. 4–6 make that arbitrariness precise.
**[philosophy, supported by theorems]**

## 4. Cantor's CH survives, as a question about matching

Even if numerosity is the better notion of "size", one question does not
go away: *is there an uncountable set of reals that cannot be put in
one-to-one correspondence with `ℝ`?* That is a question about bijections,
whatever one calls it. Taking this view, the right description is that CH
is a question about **matchability**, not about size.

A further view is that this matching question may be meaningless, or
underdetermined, rather than having a hidden true answer. The project's
results are consistent with that reading. They do not prove it.
**[philosophy]** Related arguments: `LADDER-WITHOUT-COMPLETED-INFINITY.md`
§7 (CH is indefinite under some stances, but it still has definite
arithmetic consequences), `CH-AS-COMPRESSION.md` and
`CH-PRICE-BOTH-SIDES.md` (CH is cheap to decide either way and costs no
consistency strength).

## 5. The bridge: what the fine scale says back to Cantor's

The mathematically interesting part is not either scale alone. It is how
conditions on the fine scale push on the coarse one.

1. **Bare existence of a numerosity pushes nothing.** It is a ZFC theorem,
   so it holds whether CH is true or false. **[proved here-in-project]**
2. **Nameability pushes half of Cichoń's diagram.** If some ultrafilter on
   `ℕ` (equivalently, some numerosity on `𝒫(ℕ)`) is `Δ¹₂` in a real
   parameter `a`, then the left half of Cichoń's diagram collapses to
   `ℵ₁`: `add(N) = add(M) = cov(N) = cov(M) = 𝔟 = ℵ₁`. The witnesses are
   the reals and Borel codes of `L[a]`. The right half, and the continuum
   itself, stay free. A nameable numerosity exists with `2^ℵ₀ = ℵ₂` (the
   Sacks model). **[proved here-in-project: `NAMEABLE-ULTRAFILTER-CICHON.md`
   Thm 1, PR #70; `NUMEROSITY-AND-CH.md` Thm 3.3]** So nameability forces a
   CH-shaped fragment ("the nameable world `L[a]` is big enough"), not CH.
3. **Tying proportions to length pushes CH the other way.** A numerosity
   whose proportions are *countably* additive and extend Lebesgue measure
   exists iff Lebesgue measure extends to all sets. That refutes CH, and
   costs exactly a measurable cardinal. **[proved here-in-project from
   classical ingredients (Ulam, Solovay): `NUMEROSITY-AND-CH.md` Thm 8]**
4. **The honest CH analogue is independent.** "Every set of fewer than
   continuum many reals is negligible in every length-extending
   numerosity" is equivalent to `non(N) = 2^ℵ₀`. CH implies it. It fails
   in the random-real model. So "Cantor-small" and "part–whole-negligible"
   agree under CH and can come apart without it. **[proved here-in-project:
   Prop. 9]**
5. **Freiling's darts get a number.** Under every numerosity with the
   product rule, the set `{(x, y) : y ≼ x}` has proportion exactly ½ for
   *every* linear order of the reals. The symmetry intuition behind
   Freiling's argument against CH is a theorem of part–whole counting.
   What CH adds is negligible sections. **[proved here-in-project: Thm 10]**
6. **Open, and being tested now.** Which universes have a nameable
   numerosity? Conjecture 11 says: exactly those where an ultrafilter of
   some `L[b]` survives. It passes the Cohen, random, Laver and Mathias
   tests. The open case is a real that splits every set of `L[a]`. PR #77
   showed Shelah's splitting forcing adds no Cohen, random or dominating
   real, so the earlier kills do not apply. PR #85 reduced survival
   "modulo the summable ideal" to one finite-path game, which is still
   undecided. **[open]**

**Reading.** Part–whole size answers its own CH trivially. Ordinary ZFC
facts about part–whole size say nothing about Cantor's CH. *Definable*
part–whole size forces a precise piece of CH-like behaviour on Cantor's
scale (the left half of Cichoń) and leaves the continuum free. That fits
the thesis well: what Cantor's CH asks is not settled by having a better
notion of size, because it was never really a question about size.

## 6. Historical company, and Gödel's argument

- **Bolzano**, *Paradoxien des Unendlichen* (posthumous, 1851). He noted
  that two infinite sets can be matched one to one even when one is a
  proper part of the other. He did *not* conclude that they have the same
  multitude. **[classical, from memory]**
- **Benci and Di Nasso**, "Numerosities of labelled sets: a new way of
  counting", *Advances in Mathematics* 173 (2003) 50–67; **Benci, Di Nasso
  and Forti**, "An Aristotelian notion of size", *Annals of Pure and
  Applied Logic* (2006), doi:10.1016/j.apal.2006.01.008. These give the
  modern consistent theory of part–whole size. **[source]**
- **Mancosu**, "Measuring the size of infinite collections of natural
  numbers: was Cantor's theory of infinite number inevitable?", *Review of
  Symbolic Logic* 2(4) (2009) 612–646. He traces the part–whole tradition
  (Thābit ibn Qurra, Grosseteste, Maignan, Bolzano) to Katz and
  Benci–Di Nasso–Forti, and asks whether Cantor's notion was inevitable.
  His answer is no. **[source: title and abstract]**
- **Parker**, "Set size and the part–whole principle", *Review of Symbolic
  Logic* 6 (2013). He argues part–whole sizes are arbitrary, which is the
  pushback in §3. **[source: citation]**
- **Gödel**, "What is Cantor's continuum problem?", *American Mathematical
  Monthly* 54 (1947) 515–525 (revised 1964). On its first page Gödel argues
  that Cantor's notion is in a sense *forced*. If you replace each object
  in a set by a different object, the number of objects should not change.
  So matched sets have the same number. **[source: citation; argument
  paraphrased]**

**Why Gödel's argument is contested.** Mancosu (2009) sets it out as the
main argument for inevitability and answers it with the part–whole
tradition. Parker, "Gödel's argument for Cantorian cardinality", *Noûs*
53(2) 375–393, argues that it fails twice. Its premises are not strong
enough to beat the opposing intuitions and pluralism. And its last step,
from "Cantor's notion is best for sets of physical objects that can be
swapped" to "Cantor's notion is the only acceptable one for all sets",
is invalid. **[source: abstract]** In this project's terms, Gödel's
premise is label-invariance (§1). That is exactly the property numerosity
gives up, and §3 prices what giving it up costs.

## 7. Corrections to earlier informal answers

The informal answers that led to this note were broadly right. These points
needed fixing.

1. **"`num(ℕ)² `, `2·num(ℕ)` and `num(𝒫(ℕ)) − 1` lie between `num(ℕ)`
   and `num(𝒫(ℕ))`."** As stated this mixes domains. An elementary
   numerosity on `𝒫(ℕ)` measures *subsets* of `ℕ`. `𝒫(ℕ)` itself, and
   `ℕ × ℕ`, are not subsets of `ℕ`, so they get no value. Comparisons need
   one ambient set that contains everything compared (a point-set
   numerosity on `Ω`), and `ℕ × ℕ` needs the square numerosity and the
   product rule. The clean witness is `ℕ ⊊ ℕ ∪ {x} ⊊ ℝ` inside `𝒫(ℝ)`
   (§2). The conclusion, that the CH analogue is false, is unaffected.
2. **"Nobody can write one down explicitly in ZFC."** Too strong. ZFC does
   not prove that a *definable* numerosity exists, but in `L` there is a
   `Δ¹₂` one, and also in the Sacks model. Whether you can name one
   depends on the universe (§3).
3. **"Your axiom pushes Cantor's CH partway."** It is *nameability*, not
   existence, that pushes. Existence is a ZFC theorem and pushes nothing.
   A nameable numerosity forces the left half of Cichoń to `ℵ₁` but not
   CH (§5, items 1–2). Countable additivity pushes the opposite way, to
   ¬CH (item 3).
4. **"Benci, Di Nasso and Mancosu argue Cantor's choice was a choice."**
   Roughly fair, but the roles differ. Benci and Di Nasso supply the
   mathematics. Mancosu makes the historical and philosophical case that
   Cantor's notion was not inevitable. Parker (2013) is on the other side
   about part–whole sizes.

## 8. Summary

| claim | status |
|---|---|
| Two consistent notions of size exist, coarse and fine | theorem |
| The CH analogue on the part–whole scale is false | theorem (trivial) |
| Numerosity is non-canonical, and nameable only in some universes | theorem (project, self-checked) |
| Nameable numerosity forces left-half Cichoń = `ℵ₁`, not CH | theorem (project, self-checked) |
| σ-additive length-extending numerosity refutes CH | theorem (project, from classical results) |
| Which universes have a nameable numerosity | open (splitting/summable work) |
| CH is hard *because* Cantor's notion was imposed | philosophy (this note's thesis) |
| Cantor's CH is about matchability, and may be meaningless | philosophy (this note's view) |
| Gödel's argument that Cantor's notion is forced is invalid | philosophy (Parker; disputed) |
