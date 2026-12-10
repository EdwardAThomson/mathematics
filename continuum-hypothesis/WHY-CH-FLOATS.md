# Why the continuum hypothesis floats

**Plain-language companion to [DOES-CH-HAVE-AN-ANSWER.md](DOES-CH-HAVE-AN-ANSWER.md).
Written 2026-12-04; §6 on measure added 2026-12-10.** No formulas are needed to follow
it. Where a claim is a theorem it says so; where it is a point of view it
says that too. The technical version, with sources and status labels, is
the companion note, especially its §0a and §6a.

## The question

There are infinitely many whole numbers 0, 1, 2, 3, … and there are
infinitely many real numbers (points on a line). Cantor showed in 1874
that the second infinity is strictly bigger: no list of reals, however
long, contains them all. (His famous diagonal proof, used below, came in
1891.) He then asked whether there is any infinity *in between*. His guess
of 1878, that there is none, is the continuum hypothesis (CH).

Gödel (1938) and Cohen (1963) proved that the standard axioms of
mathematics (ZFC) can neither prove nor disprove CH. So the question this
piece asks is not "what is the answer?" but "why is there no answer, and
what exactly is left undecided?"

The short version: CH is undecided because two axioms *declare* that
certain infinite collections exist without saying what is in them. One is
the Power Set axiom. The other is the Axiom of Choice. Everything an
ordinary person could test about CH is settled without them.

## 1. Writing down the whole numbers, and writing down the reals

**The whole numbers** can be written down one after another. The list
never ends, but every individual number turns up at some finite stage:
wait long enough and you reach 1,000,000. Each item is finite. Only the
list goes on for ever.

**The reals** are worse, in two ways. Think of a real number between 0 and
1 as an infinite sequence of yes/no answers (its binary digits), or
equivalently as a *subset* of the whole numbers: "which positions hold a
1?". The collection of all such subsets is called the *power set* of the
whole numbers.

1. **No single item ever finishes.** A subset such as "the positions where
   the digits of π are odd" is an infinite sequence of answers. You can
   never write down even one of these completely; you can at best write a
   rule that generates it.
2. **The list cannot be made at all.** Cantor's diagonal argument shows
   that for any step-by-step listing of subsets, there is a subset it
   misses: go down the list, and at step *n* do the opposite of what the
   *n*-th subset does at position *n*. So it is not "an endless process".
   It is not a process. **[theorem, Cantor 1891]**

## 2. The leap: Power Set declares, it does not build

Almost every axiom of set theory is a *construction step* applied to
things you already have: pair two things, take the union of a collection,
pick out the members of a set that have some property. Power Set is
different. It simply says: *the collection of all subsets of the whole
numbers exists, as one finished object.* It does not say what is in it.
It cannot, since by §1 there is no way to list the contents.

That is the gap CH falls through. Cohen's method (forcing) works by adding
a new subset of the whole numbers that the axioms cannot rule out: a
sequence of yes/no answers built so that it avoids every rule the
existing universe can state. If Power Set pinned down exactly which
subsets exist, there would be nothing to add. Because it only says "all of
them, whatever they are", you can add one, or a million, or ℵ₂ many, and
every axiom still holds. By doing so you can make the number of reals the
first uncountable size (CH true), the second (CH false), the seventeenth,
and so on. **[theorem: Cohen; Solovay; Easton]**

There is one exception, which shows this is not a free-for-all: the number
of reals can never be ℵ_ω, the first size reached by an endless climb
through ℵ₁, ℵ₂, ℵ₃, …. **[theorem, König]**

**A second application of Power Set is hidden in the question.** CH talks
not just about reals but about *collections of reals*: "every infinite
collection of reals is either listable or as big as all the reals". So to
even state CH you need the collection of all collections of reals: Power
Set again, one level up. Rathjen proved (2016) that in a natural theory
where the reals form a finished set but the collections of reals do not,
the theory cannot even prove that CH is either true or false.
**[theorem, Rathjen; see the
companion note §5 and §6a]**

## 3. Choice: socks and boots

Bertrand Russell's example (1919; he used boots). You have infinitely
many pairs of boots and want to pick one boot from each pair. Easy: always take the left one.
That is a *rule*. Now do the same with infinitely many pairs of socks.
The two socks in a pair are identical; there is no "left sock". You need
infinitely many arbitrary choices, with no rule that makes them.

The Axiom of Choice says: such a selection exists anyway. Like Power Set,
it declares that something exists without telling you what it is.

**"But real socks can be told apart by where they are."** True, and for
sets of real numbers this reply works surprisingly often. From any pair of
reals, take the smaller one: the number line itself is the rule, and no
Choice is needed. Even if infinitely many pairs crowd towards one point,
each pair is still two distinct points, so "take the one further left"
still works.

It breaks only when a single bundle crowds towards *every* point. Group
together all reals that differ by a fraction. The bundle containing √2
holds √2 − 1.4, √2 − 1.41, √2 − 1.414, … and also √2 − 1.5, √2 − 1.42,
√2 − 1.415, …, closing in on 0 from both sides without reaching it, so "nearest to 0" has no winner, and the same goes
for any distance rule. You can always grab one member of *one* bundle. But
there are uncountably many bundles, most with no name, and no rule
anyone can write down is guaranteed to handle them all. "Pick one from each anyway" is what Choice permits, and
doing it produces Vitali's set (1905), which has no sensible length.
**[theorem]** Real socks never meet this case: they have size, so only
finitely many fit in a room. Choice is needed only once you accept
completed infinities.

**What Choice does to CH.** Applied to the reals, Choice says they can be
lined up in a single well-ordered list, one after another, transfinitely.
Once every collection can be lined up like that, any two infinite sizes
can be compared, and they fall into one ladder ℵ₀, ℵ₁, ℵ₂, …. Only then
does CH become the single, sharp question "which rung is the continuum
on?".

Without Choice the question splits into two statements.

| form | what it says | involves Choice? |
|---|---|---|
| "No size in between" (Cantor's original) | every infinite collection of reals is either listable or as big as all the reals | no |
| "The continuum is ℵ₁" | the reals can be lined up so that each has only countably many before it | yes: it says the reals can be well-ordered, which is a piece of Choice |

With Choice the two are the same statement.

Solovay built a universe (1970, from
one large but modest assumption, an inaccessible cardinal) where every
infinite collection of reals is either listable or as big as all the
reals, so "nothing in between" holds. Yet in the same universe the reals
cannot be lined up at all, so "the continuum is ℵ₁" is false, and in fact
ℵ₁ and the continuum cannot even be compared. **[theorem, Solovay]**

Choice is also what produces the strange sets: sets of reals with no
sensible length (the ones behind the Banach–Tarski paradox) and
uncountable sets with no "solid core". Those strange sets are exactly where
any counterexample to CH, or any witness for it, has to live.

## 4. But Choice is not what makes CH undecidable

It is tempting to blame both axioms equally. That is not quite right.

- **CH is undecidable even without Choice.** Forcing works in set theory
  without Choice, and the same independence results go through.
  **[theorem]**
- **Gödel's universe needs no choosing.** Gödel's constructible universe
  *L* builds everything in stages, in a fixed order, so every set comes
  with a built-in place in line. There, the reals are lined up by a
  definite rule, with no arbitrary choices, and CH is true. **[theorem,
  Gödel]**

So the root is Power Set: it leaves open which subsets exist, and so how
many reals there are. Choice comes second. It turns that open-ended
collection into a single ladder of sizes, which is what lets CH be asked
as one question, and it supplies the undescribable sets where CH's
content lives. Choice on its own does not give CH either: it lines the reals up
in *some* order, but says nothing about how long that order is. Both
forms of CH stay undecided, with or without Choice.

## 5. The everyday version needs none of this

Here is what can be said about CH with no exotic machinery: standard
axioms only, no large infinities, no clever constructions.

- **Every set you can build step by step obeys CH.** Any collection of reals built
  from intervals by repeated unions, intersections, complements and
  limits (a *Borel* set), or the image of one under a continuous map, is
  either listable or as big as all the reals. **[theorem: Cantor–Bendixson,
  Alexandrov–Hausdorff, Suslin]** A counterexample to CH, if there is one,
  cannot be described that way.
- **The intuition against CH holds for every rule of the same kind.**
  Freiling's thought experiment: assign to each real a listable set of
  "forbidden" reals, then throw two random darts. Almost surely neither
  dart lands in the other's forbidden set. For every rule of the Borel or
  analytic kind, that is a theorem. **[theorem: Fubini;
  proofs/FREILING-DARTS-AS-NAMING.md]** Freiling's argument against CH only
  runs into trouble for rules that cannot be built that way (§6 says
  exactly where).
- **Nothing finite depends on CH.** No fact about whole numbers, no
  computation and no Busy Beaver value can be changed by assuming CH or by
  denying it. Assuming CH proves nothing new about sets of whole numbers
  either. Denying CH has one consequence there: some real must lie outside
  Gödel's universe *L* (§4). Neither assumption changes any simply stated
  fact about sets of whole numbers (precisely: nothing up to the level
  called Σ¹₂; companion note §2). **[theorem: Gödel; Cohen; Shoenfield;
  standard forcing argument]**
- **Most of the mathematics used in science lives far below this level.**
  Feferman argued that the analysis used in physics can be done in
  systems with no full power set and only weak forms of choice, and
  reverse mathematics finds many core theorems in systems far weaker than
  set theory. **[Feferman 1992; "many", not "all"]**

So the parts of CH that a person could ever test come out settled, and
cheaply: collections you can build step by step follow CH, rules of the same kind
follow the anti-CH intuition, and nothing finite cares. What remains is a question
about collections and choices that nobody can exhibit.

## 6. Measure: a second way to say "small"

So far "small" has meant *countable*: a set you can list. Analysis has a
second ruler, *length* (measure). A set of reals is **null** if it can be
covered by intervals whose total length is as small as you like. Every
countable set is null: cover the first point by an interval of length
ε/2, the second by one of length ε/4, and so on. The converse fails.
Cantor's middle-thirds set is null, yet it is as big as all the reals.
Length is also probability: a dart thrown at random lands in a null set
with probability 0. Here is what this second ruler says about CH. The
technical versions are in [`proofs/NUMEROSITY-AND-CH.md`](proofs/NUMEROSITY-AND-CH.md)
§3.3–3.4 and [`proofs/RANDOM-REAL-AND-ULTRAFILTERS.md`](proofs/RANDOM-REAL-AND-ULTRAFILTERS.md).

**The measure version of CH is a separate question, and it is undecided
too.** Cantor asked whether every set of reals smaller than the continuum
is listable. The measure question asks whether every such set is null.
(Set theorists write it `non(N) = 𝔠`.)

- CH implies it. Under CH, "smaller than the continuum" means countable,
  and countable sets are null.
- It does not imply CH. It also holds in universes where CH fails, for
  example under Martin's axiom, or after adding ℵ₂ Cohen reals to
  Gödel's *L*.
- It can fail. Add ℵ₂ *random* reals to *L* (reals built from fair coin
  flips). The old reals, the ones already in *L*, now number only ℵ₁,
  fewer than the continuum, and yet they are not null.

So "few points" and "no length" agree when CH holds, and they can come
apart when it fails. **[theorem, classical; proofs/NUMEROSITY-AND-CH.md
Prop 9]**

**Length for every set refutes CH, but only at a large-cardinal price.**
Ordinary length (Lebesgue measure) does not reach every set: Vitali's set
from §3 has none. Suppose length could be extended to *every* set of
reals, still adding up correctly over countably many pieces. Then the
continuum is enormous: at least a weakly inaccessible cardinal, so it is
not ℵ₁, not ℵ₂, and not any ℵ_n. **[theorem, Banach–Kuratowski 1929,
Ulam 1930]** That assumption has exactly the strength of a measurable
cardinal, so ZFC cannot prove it is even consistent. **[theorem, Solovay
1971]** Solovay's universe in §3 takes the other way out: there every set
of reals has a length, because Choice fails. **[proofs/NUMEROSITY-AND-CH.md
Thm 8]**

**Freiling's darts come out at exactly one half.** Under CH, Sierpiński
built the set that defeats Freiling's argument. Line the reals up in a list
of length ℵ₁ and take all pairs (*x*, *y*) where *y* comes at or before *x*.
Fix *x*: only countably many *y* come before it, so that slice has length 0.
Fix *y*: all but countably many *x* come after it, so that slice has length 1.
Throw *x* first, and the chance that *y* lands before it is 0. Throw *y*
first, and the chance is 1.

Now count pairs instead of throwing darts one at a time. Take any *n*
reals. Exactly n(n+1)/2 of the n² ordered pairs have *y* at or before *x*,
whatever the order is: about half. Part–whole counting (sizes defined as
limits of finite counts, called *numerosity*) therefore gives this set
proportion exactly ½, in every universe and for every way of lining up
the reals. **[theorem in ZFC, a finite counting identity; project proof,
checked by its author only; proofs/NUMEROSITY-AND-CH.md Thm 10]** So the
symmetry step in Freiling's argument is right. What breaks is "throw one
dart, then the other": swapping the order of the throws is only allowed
for sets that have an area (Fubini's theorem), and this set has none. The
same picture appears whenever every set below the continuum is null, CH
or not. In the random-real universe no set has slices of length 0 one way
and 1 the other. **[classical; Friedman 1980]**

**One random real destroys every way to choose sides that the old universe can name.** An
*ultrafilter* on the whole numbers is a rule that calls every set of whole
numbers "large" or "small": of a set and its complement exactly one is
large, finite sets are small, and two large sets overlap in a large set.
It is the ruler behind part–whole counting, and it is a choice of sides
for infinitely many pairs, like §3's socks. In Gödel's *L* there is one
with a short definition. Add one random real to *L*: an infinite sequence
of fair coin flips, chosen to avoid every null set *L* can describe. CH
still holds in the new universe. But no ultrafilter that can be defined
from the sets of *L* survives. The reason is a measure argument. Ask the
rule about the set of positions where the coin showed heads. Changing
finitely many flips cannot change the verdict, so by the zero–one law the
verdict "large" has probability 0 or 1. But swapping heads and tails
turns the set into its complement and swaps the verdict, so the
probability must be ½. Contradiction. **[theorem: Schilhan (arXiv
1912.09138, Cor 6.4 and Thm 6.2); the short proof above is the project's,
AI-refereed once; proofs/RANDOM-REAL-AND-ULTRAFILTERS.md Thms 1–2]**

**What measure adds.** Measure does not settle CH. Its natural weak form
(every set below the continuum is null) is a separate question that CH
settles but that also survives without CH. Its strongest form (length for
every set) refutes CH, but only by assuming a large cardinal. What measure
does show is where the intuitions against CH come from. Freiling's darts
and the coin-flip argument both rest on symmetry, and symmetry holds
exactly: the darts count is ½, and no rule named before the coins are
flipped can favour heads over tails. The failures come only when a probability has to be computed in a
particular order, or a side has to be picked from a perfectly balanced
pair. Both failures are made by Choice: Sierpiński's set needs the reals
lined up in a single list, and an ultrafilter picks a side from every
balanced pair at once. That is the same place §3 found Choice at work.

## 7. So does CH have an answer?

Two serious positions, and this piece does not pretend to refute either.

- **There is one true universe of sets** (Gödel's view, and Woodin's).
  Then the power set really does have definite contents, and CH is true or
  false; we just have not found the right new axiom. Woodin's current
  programme ("Ultimate L") would make CH true. The forcing-axiom programme
  makes it false, with the continuum equal to ℵ₂.
- **The power set is declared, not built** (Poincaré and Weyl a century
  ago, Feferman more recently, who asked in 2011 whether CH is "a definite
  mathematical problem" at all). Then CH is a question about what two
  declarations commit us to, and the commitment is too vague to settle it.

The project's pricing work adds one precise fact to this. Measured by how
complicated a statement must be to force each answer, CH is the *only*
cheap value: one collection of reals can certify it. Every alternative
(the second size, the third, any finite rung) costs the same, higher
price, and none is singled out. So if CH is false, the axioms do not even
hint at what replaces it. That favours CH only if one believes the
simplest certificate is the true one, which is a preference for
smallness, not a proof. **[project theorems, reviewed by an AI referee, not
yet by a human; see companion note §3]**

**The project's view.** The project leans to the second position: CH,
as a question with one true answer, is meaningless. It is not a question
about numbers people use. It is a question about the contents of two
axioms that declare infinite collections without building them, and
axioms are chosen by people. Which ones to adopt is the ultimate "axiom
of choice". Pick axioms that make CH true and it is true; pick others and
it is false; nothing outside the choice says which is right. What keeps
the question from being empty is the mathematics around it: inside any
one universe CH has a value, its consequences can be worked out exactly,
and the testable parts (§5) and the measure and part–whole versions (§6)
have real answers. Those fundamentals are solid. The bare question "is CH
true?" is not. **[view]**

## Sources

The companion note [DOES-CH-HAVE-AN-ANSWER.md](DOES-CH-HAVE-AN-ANSWER.md)
lists sources and the status of every result. Additional items cited here:

- G. Vitali (1905): the set with no sensible length.
- B. Russell, *Introduction to Mathematical Philosophy* (1919), ch. 12
  "Selections and the multiplicative axiom" (boots and socks).
- R. M. Solovay, "A model of set-theory in which every set of reals is
  Lebesgue measurable", *Annals of Math.* 92 (1970).
- S. Feferman, "Why a little bit goes a long way: logical foundations of
  scientifically applicable mathematics", *PSA 1992*, vol. 2; "Is the
  Continuum Hypothesis a definite mathematical problem?", EFI project
  paper (2011).
- S. Banach and C. Kuratowski, "Sur une généralisation du problème de la
  mesure", *Fund. Math.* 14 (1929); S. Ulam, "Zur Masstheorie in der
  allgemeinen Mengenlehre", *Fund. Math.* 16 (1930): length on every set
  forces a very large continuum.
- R. M. Solovay, "Real-valued measurable cardinals", in *Axiomatic Set
  Theory*, Proc. Symp. Pure Math. 13, part I (1971).
- H. Friedman, "A consistent Fubini–Tonelli theorem for nonmeasurable
  functions", *Illinois J. Math.* 24 (1980).
- J. Schilhan, "Coanalytic ultrafilter bases", arXiv:1912.09138.
- T. Bartoszyński and H. Judah, *Set Theory: On the Structure of the Real
  Line* (1995): the measure version of CH (`non(N)`) in the Cohen and
  random models.
- C. Freiling, "Axioms of symmetry: throwing darts at the real number
  line", *JSL* 51 (1986).
