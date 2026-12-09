# Where the continuum hypothesis first touches naming, and how far it can move it

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](README.md).

Written 2026-11-27. Follow-up to `CONTINUUM-HYPOTHESIS-NOTES.md` and
`ZERMELO-UNIVERSE-NAMING.md`. Two questions: how short is a formula whose
named number depends on CH, and how much can changing CH move a naming
*function*?

Tags as elsewhere: **[script]** computed by `ch-naming/ch_formula.py`,
**[paper]** argued here and not independently checked, **[classical]**,
**[expected]**, **[open]**. The forcing arguments in §3 are sketches that
use standard forcing technology without writing out the details.

## 0. In plain language

- **CH fits in 535 symbols** of Rayo's language, and a formula that names 1
  if CH is true and 0 if it is false fits in 1,147. These are upper bounds
  from an explicit formula, not minimal sizes. Rayo's number uses 10¹⁰⁰
  symbols, so the dependence on CH starts almost at the very bottom.
- **That is a statement about which number a formula names, not about the
  record.** It does not show that the largest number nameable in 1,147
  symbols depends on CH. Records do change from one universe to another,
  but in every case I can prove, the cause is which sets of reals exist,
  not CH (§3a). Given large cardinals, assuming CH actually makes the first
  third-order level of records stable.
- **Changing CH barely moves the growth of naming.** The two standard ways
  of changing CH are forcing constructions. Making CH true this way cannot
  speed up third-order naming by more than a linear change in symbol
  count. Making it false cannot lift third-order naming past the
  fourth-order rung of the old universe. So CH can flip individual named
  numbers, but it moves a naming function by less than one rung.
- **For naming over the Zermelo universe and for Rayo, the effect is at
  most linear.** Neither construction can speed these up by more than a
  linear change in symbol count.
- The bounds go one way: they limit how much *faster* the new universe can
  name. The other direction is known only when the old universe can be
  described inside the new one, as with Gödel's `L`.

## 1. CH written out

`ch-naming/ch_formula.py` builds the sentence from the primitives `∈`, `=`,
`¬`, `∧`, `∃`, `∀` and counts symbols by the convention of
`rayo-notes/convention-notes.md`, with every operand parenthesised (atom 3,
`¬(A)` 3 + |A|, `Qx(A)` 4 + |A|, `(A)∧(B)` 5 + |A| + |B|).

To stay short the sentence avoids ordered pairs, functions and a definition
of `ω`:

```
Fin(S)  : every nonempty family of subsets of S has a ⊆-maximal member
Ctbl(C) : C is covered by a ⊆-chain of finite sets
Inf(X)  : X is nonempty and every element of X belongs to an element of X
CH*     : ∃X [ Inf(X) ∧ ∃K ( K is a ⊆-chain ∧ every member of K is Ctbl
                           ∧ every subset of X is a member of a member of K ) ]
```

**Lemma 1.** ZFC proves `CH* ↔ CH`. *Proof.* `Fin` is Tarski's definition
of finiteness. A union of a chain of finite sets is countable, and every
countable set is such a union, so `Ctbl` means countable. `Inf(X)` implies
that `X` is infinite, because a finite nonempty set has an element of
maximal rank, which belongs to no element of the set; and `Inf(ω)` holds.
A set covered by a chain of countable sets has size at most ℵ₁: a cofinal
well-ordered subchain has length at most `ω₁`, since its `α`-th member has
at least `|α|` elements. So `CH*` gives `2^{|X|} ≤ ℵ₁` for an infinite
`X`, hence `2^ℵ₀ ≤ ℵ₁`. Conversely, under CH take `X = ω` and the initial
segments of an `ω₁`-enumeration of `P(ω)`. ∎ **[paper; ingredients
classical]**

| formula | symbols | nodes |
|---|---|---|
| `a ⊆ b` | 21 | 6 |
| `K` is a chain | 92 | 26 |
| `Fin(S)` | 149 | 41 |
| `Ctbl(C)` | 306 | 84 |
| `Inf(X)` | 45 | 12 |
| `CH*` | 535 | 146 |
| `x = 1` if CH, `x = 0` otherwise | 1,147 | 313 |

**[script]** The script also evaluates `⊆`, "chain", `Fin` and `Inf` in
the 16-element universe `V₄` against their intended meaning (`Inf` must
fail on every set there), and checks that a deliberately wrong variant of
`Fin` fails. That tests the encoding of the building blocks, not Lemma 1.

A first version required `X` to be countable and not finite, which cost
953 symbols for `CH*` and 1,983 for the naming formula. Requiring only
`Inf(X)` is enough and much cheaper.

The naming formula is `(CH* ∧ x = {∅}) ∨ (¬CH* ∧ x = ∅)` and contains two
copies of `CH*`. Two copies cannot be avoided by a rearrangement alone,
meaning a formula built from one copy of `CH*` and parts whose meaning
does not depend on the universe (as `x = ∅` and `x = {∅}` do not). In
a language with only `¬`, `∧`, `∃`, a formula `F(x)` containing a sentence
`σ` once is either increasing or decreasing in the truth value of `σ`, for
each `x`, in the same direction. But the naming formula must be true at
`x = 1` exactly when CH holds and at `x = 0` exactly when it fails, which
needs both directions. **[paper]** This does not exclude a formula with
one copy of `CH*` and one of a shorter, different sentence equivalent to
its negation. A one-copy formula would have to put `x`
inside the CH-like part, and I did not find one.

Both figures are surely still improvable (`Ctbl` is more than half of
`CH*`). The minimal size of a formula whose named number depends on CH is
**[open]**, and I know of no lower bound beyond the trivial one.

Every quantifier in `CH*` can be bounded by `V_{ω+4}`, so the same formula
has the same meaning over `V_{ω+ω}`. Its truth is decided by `V_{ω+2}`, the
third-order level, as in `LARGE-CARDINALS-AND-THE-LADDER.md` §2.4.

## 2. The naming relation versus the record

There are two different things that could depend on CH.

- **The naming relation** "formula `φ` names `m`". This depends on CH for a
  formula of 1,147 symbols, by §1, in Rayo's language, over `V_{ω+ω}`, and
  (suitably rewritten) in third-order arithmetic.
- **The record** `N(n)`, the largest number named by any formula of size
  `≤ n`. A CH-dependent formula changes the record only if it is the
  record holder at its size, and nothing here shows that.

**What is known about records.** Let `N₃^W` be third-order naming in a
universe `W`. If `G` adds `ℵ₂` Cohen reals to `L`, then
`N₃^{L[G]}(c + D·log₂(n+2)) > N₃^L(n)` for all `n` (Proposition 4 below), so
the two functions are not equal. That difference comes from the new sets of
reals in general, not from CH in particular. §3a takes this further.

## 3. How far forcing can move a naming function

`N_k^W` is naming in `k`-th order arithmetic, full semantics, evaluated in
the universe `W`. `D` is the constant of `ZERMELO-UNIVERSE-NAMING.md` §1
(the cost per bit of writing a number), and "the Berry step" is the Lean
lemma described there. `Z^W` is naming over `V_{ω+ω}` as computed in `W`, and
`N₁^W` is Rayo-style naming over `W`.

The method is the same throughout. If `P` is a forcing notion that is
definable in the ground universe `V` and weakly homogeneous, then every
sentence about `V[G]` with number parameters is decided by the trivial
condition, and "`1 ⊩ φ`" is obtained from `φ` by a translation that
replaces each quantifier by a quantifier over names and adds a bounded
number of symbols per connective. So a formula naming `m` in `V[G]` turns
into a formula of linear size naming `m` in `V`. **[classical: the forcing
theorem and homogeneity; the linear size is expected]** What varies is the
order of the objects needed to serve as names.

**Proposition 2 (forcing CH to be true).** Let `P` be the forcing of
countable sequences of reals ordered by end-extension. It is σ-closed, adds
no reals, and forces CH. **[classical]** For every `k ≥ 3` there is `c` with

```
N_k^{V[G]}(n) ≤ N_k^V(c·n + c)      for every n.
```

*Proof sketch.* Conditions are coded by reals. A name for a set of reals is
a set of pairs (real, condition), again a set of reals. So names for
third-order objects are third-order objects, and likewise at each higher
order. ∎ **[paper, sketch]**

**Proposition 3 (forcing CH to be false).** Let `P` add one Cohen real for
each set of reals of `V`: conditions are finite partial functions from
`P(ℝ) × ω` to `{0, 1}`. It forces `2^ℵ₀ ≥ ℵ₂`, since `V` has at least `ℵ₂`
sets of reals and cardinals are preserved. **[classical]** For every `k ≥ 2` there is `c` with

```
N_k^{V[G]}(n) ≤ N_{k+1}^V(c·n + c)      for every n.
```

*Proof sketch.* A condition is a finite set of sets of reals with finite
data, a third-order object. The forcing has the countable chain
condition, so a name for a real is a countable set of conditions with
finite data, still third-order. A name for a set of reals is a set of
those, which is fourth-order. So each order goes up by one. ∎ **[paper,
sketch]**

For `k = 2` this is consistent with the known fact that `Σ¹₃` truth can
change under forcing when there are no large cardinals.

**Proposition 4 (a definable ground).** In `L[G]` with `G` as in
Proposition 3 (over `L` this adds `ℵ₂` Cohen reals), there is `c` with `N₃^{L[G]}(c + D·log₂(n+2)) > N₃^L(n)`.

*Proof sketch.* In `L[G]` the constructible reals are a `Σ¹₂` set, and a
set of reals is in `L` iff it belongs to some `L_β` coded by a well-founded
relation on a set of reals. So the third-order structure of `L` is
definable in the third-order arithmetic of `L[G]`. It has size `ℵ₂^L`,
which is the continuum of `L[G]`, so some set of pairs of reals enumerates
its third-order objects by reals, and relative to such an enumeration its
satisfaction relation is a set of reals. The resulting truth set does not
depend on the enumeration. The Berry step applies. ∎
**[paper, sketch]**

So `N₃^L < N₃^{L[G]} ≤ N₄^L` up to the stated rescalings: adding `ℵ₂`
Cohen reals to `L` speeds third-order naming up, by less than one rung.
(By Proposition 6 the speed-up is not due to CH failing.)

**Proposition 5 (the Zermelo universe and Rayo).** For either forcing,

```
Z^{V[G]}(n) ≤ Z^V(c·n + c)      and      N₁^{V[G]}(n) ≤ N₁^V(c·n + c).
```

Over `L`, with the Cohen forcing, both hold in the other direction as well
(relativise each formula to `L`), so `Z` and Rayo's function have the same
growth class, up to linear rescaling, in `L` and in `L[G]`.

*Proof sketch.* Both forcings are definable elements of `V_{ω+ω}` (this
is why Proposition 3 indexes the Cohen reals by `P(ℝ)` and not by the
ordinal `ω₂`, which is not in `V_{ω+ω}`), the
`V_{ω+ω}` of `V[G]` is `V_{ω+ω}[G]`, and names for its elements lie in
`V_{ω+ω}`. For Rayo the names range over all of `V`. In both cases
quantifiers over the extension become quantifiers over the same domain in
the ground universe. ∎ **[paper, sketch]**

So for `Z` and for Rayo, CH is invisible at the level of growth class, at
least in the direction "the extension is not faster", although it decides
individual names from about 1,150 symbols on. Truth of `V_{ω+ω}^L` is not
definable *without parameters* over `V_{ω+ω}^{L[G]}`. (With parameters it
trivially is: the truth set is a set of numbers, so it is an element.) If
it were, then by weak homogeneity a sentence `φ` holds in `V_{ω+ω}^{L[G]}`
iff "`1 ⊩ φ`" holds in `V_{ω+ω}^L`, with no reference to `G`, so truth of
`V_{ω+ω}^{L[G]}` would be definable over itself without parameters,
against Tarski. So the Berry-step route of Proposition 4 is closed at this
level. That does not show the records agree.

**Conditions for the linear size of the translation.** (From the
independent check, `reviews/ZERMELO-CH-PROOF-CHECK.md` C1.)

1. The atomic forcing relation is one fixed formula. For `N_k` it is a
   recursion of bounded depth. For `Z` and Rayo it is "there is a partial
   forcing relation closed under the clauses and containing the triple",
   and such relations exist inside `V_{ω+ω}` for names of rank below
   `ω + j`.
2. `¬` and `∃` each add a bounded number of quantifiers over conditions,
   with no copying of subformulas.
3. The forcing is definable without parameters and weakly homogeneous.

For `N_k` the forcing language is restricted to names of a given order, so
one also needs every order-`j` object of the extension to have a name of
order `j` (Proposition 2) or `j+1` (Proposition 3, using nice names),
which is what the two proof sketches argue. **[paper, sketch]**

## 3a. Does a record depend on CH?

Added 2026-11-27. Short answer: records do change between universes, but
in every case I can prove, the cause is which sets of reals exist, not
whether CH holds. With large cardinals, CH even makes one level of records
more stable. The question in its sharp form stays open.

**Proposition 6 (records change with CH true on both sides and the same
reals).** Let `G` be generic over `L` for the collapse of `ω₂` to `ω₁` by
countable conditions. Then `L` and `L[G]` have the same reals, both satisfy
CH, and

```
N₃^{L[G]}( c + D·log₂(n+2) ) > N₃^L(n)      for every n.
```

So `N₃^L ≠ N₃^{L[G]}`: the two functions cannot be equal, since a
non-decreasing function `f` cannot satisfy `f(c + D·log₂(n+2)) > f(n)` for
all `n`.

*Proof sketch.* The forcing is σ-closed, so it adds no reals and preserves
`ω₁`, and CH still holds. A set of reals is in `L` iff it belongs to some
`L_β` with `β < ω₂^L`, and in `L[G]` such an `L_β` has size `ℵ₁`, the
continuum, so it is coded by a set of reals. `L` has `ℵ₂^L` sets of reals,
which is again the continuum of `L[G]`. So the third-order structure of
`L` and its truth are definable in the third-order arithmetic of `L[G]`,
exactly as in Proposition 4. The Berry step. ∎ **[paper, sketch]**

So neither "same reals" nor "same answer to CH" keeps a third-order
record fixed. What moved the record here is the new sets of reals.

**Proposition 7 (where large cardinals and CH freeze records).**

- With a proper class of Woodin cardinals, second-order truth is the same
  in every set-forcing extension. So the second-order naming relation, and
  hence the record `N₂`, is exactly the same function in all of them.
  **[classical: Woodin; application as in
  `LARGE-CARDINALS-AND-THE-LADDER.md` §2.3]**
- With a proper class of measurable Woodin cardinals, any two set-forcing
  extensions that satisfy CH (`V` itself counts only if CH holds in it) satisfy the same `Σ²₁` sentences (sentences
  "there is a set of reals such that …" with only real and number
  quantifiers after it). **[classical: Woodin's `Σ²₁` absoluteness; see
  Larson, *The Stationary Tower* (2004). I have not checked the exact
  hypothesis against Larson. Some statements use one measurable Woodin
  cardinal and restrict to forcings smaller than it.]** So
  the record for naming by `Σ²₁` formulas is exactly the same function in
  all forcing extensions satisfying CH. **[paper: a `Σ²₁` formula names
  `m` iff one `Σ²₁` sentence and one `Π²₁` sentence hold]**
- No such statement holds among extensions where CH fails. "The continuum
  is at most `ℵ₂`" is `Σ²₁` (there is one set of reals coding a
  well-ordering of the reals together with, for each initial segment, a
  well-ordering of it with countable initial segments; "well-ordering" is
  said as "no descending sequence", a quantifier over reals) and is true in some of them and false in others.
  **[classical ingredients]** That makes the `Σ²₁` naming *relation*
  differ between them. Whether the `Σ²₁` *record* differs is not shown.

So at the first third-order level the effect of CH is the opposite of
what the thread started with: assuming CH is what makes the answers
stable.

**The sharp question, still open.** Is there a universe `V` and a forcing
extension `V[G]` with the same sets of reals up to the change needed to
flip CH, such that some record differs *because* CH flipped? Stated that
way the question is not precise, and I do not see how to make it precise:
any forcing that changes CH also adds sets of reals (Proposition 2's adds
new sets of reals, Proposition 3's adds reals), and Proposition 6 shows
that adding sets of reals alone can move a record. What can be said is:

1. to show a record differs, the only method here is the Berry step, which needs
   one universe to define the other's truth at the same order;
2. to show a record is the same, the only method is exact agreement of
   the naming relation (Proposition 7);
3. between those, the linear bounds of §3 leave room for the records to
   agree or to differ.

**[open]**

## 4. What this does not show

1. Nothing bounds how much *slower* naming can be in the extension when the
   ground universe is not definable in it. The ground is definable from a
   parameter (Laver, Woodin), but the parameter need not be nameable.
   **[classical for the definability; the consequence is paper]**
2. The bounds are for these two forcings. A forcing that is not weakly
   homogeneous can code information into the extension, in the way that
   `ABOVE-RAYO.md` Proposition 4 codes a fast function into the height of a
   universe. So "CH moves naming by less than a rung" means: by the
   standard homogeneous constructions.
3. Universes not related by forcing are not covered. Forcing axioms and
   `V = Ultimate L` are not obtained from each other this way.

## 5. Open items

1. The minimal size of a CH-dependent naming formula (§1). A one-copy
   version would need `x` inside the CH-like part.
2. A precise form of "a record differs because of CH", and an answer
   (§3a). Also whether `Z(n)` or `Rayo(n)` differ between any two forcing
   extensions at all: §3 only gives linear bounds for them.
3. Write out the linear-size forcing translation used in §3. The
   literature check (`ZERMELO-NAMING-LITERATURE.md` §2) found it nowhere
   with a size bound. That check also found none of the naming statements
   of §3 in the literature. Their set-theoretic ingredients are standard.
4. `CH*` in third-order arithmetic proper, with a symbol count in a fixed
   typed language. The project has no fixed convention for that language.

## 6. Check log

**2026-11-27, self-check** by the author of the note, so not independent.
Lemma 1 and the script's formula were re-read clause by clause against
each other: no change at that point. (Later the same day the formula was
shortened from 953 to 535 symbols by weakening the condition on `X`; see
§1.) Proposition 3 originally indexed the Cohen reals by
`ω₂`, which needed ordinals coded by well-orderings and did not fit inside
`V_{ω+ω}` for Proposition 5. It now indexes them by `P(ℝ)`. Proposition 4's
proof now says how the ground's third-order structure and its truth are
defined. The last remark of §3 now has its one-line proof. The linear size
of the forcing translation is still **[expected]**: it is the standard
recursive definition of forcing, with a bounded number of symbols added
per connective and quantifier, but it is not written out here.

**2026-11-27, independent check.** A separate reader checked this note
(`reviews/ZERMELO-CH-PROOF-CHECK.md`) and re-ran the script. No
proposition broke. Fixed as a result: the last remark of §3 needed
"without parameters" and homogeneity; the conditions for linearity of the
forcing translation are now stated; "making CH false speeds naming up"
after Proposition 4 was a wrong attribution; the `Σ²₁` form of
"continuum at most `ℵ₂`" is spelled out; the two-copies remark is scoped;
budgets use the constant `D` in place of 6; proofs cite the Lean lemma in
place of Claim B.
