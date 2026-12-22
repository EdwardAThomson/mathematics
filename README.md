# mathematics

Public mathematics research and write-ups.

## large-numbers/

**Coming from the video?** Start with [From text messages to the number ladder](large-numbers/FROM-TEXT-MESSAGES-TO-THE-NUMBER-LADDER.md).

What is the largest number you can name in n symbols, and what decides how
fast that grows? For any fixed rulebook there is a largest such number, but
no rulebook is final: adding a notion of truth the current rulebook cannot
express always gives a faster one. The main results:

- **Provable naming is Busy Beaver class.** The largest number a theory can
  provably name in n symbols lies between two Busy Beaver functions, for
  every consistent, computably axiomatized theory containing a weak base
  theory. A second such theory can match or exceed the first theory's
  record with a budget of O(n log n) symbols. Machine-checked in Lean 4.
- **A ladder of truth layers** above that, from arithmetic truth through
  Rayo's function and beyond, with the famous big numbers placed on it.
  Mostly paper arguments, labelled as such and not yet read by anyone
  outside the project.

Most of these results are classical in substance or unstated folklore;
what the project adds is mainly the Lean mechanization, plus a few paper
results described in the README below. Each note labels its
claims as machine-checked, paper or classical. Start with
[`large-numbers/README.md`](large-numbers/README.md).

## continuum-hypothesis/

Does the continuum hypothesis have a real answer, or is it meaningless
because forcing can make it either true or false? A plain-language essay
and a technical review. Everything you could test about CH is settled
cheaply: simply describable sets (Borel, analytic) obey it, rules of the same kind
obey Freiling's anti-CH intuition, and nothing finite depends on it. What is left concerns
collections that the Power Set and Choice axioms declare without building.
The notes also measure size in two other ways: by measure (length), where
the natural version of CH is a separate undecided question, and by
numerosity (part–whole counting), where the literal CH is trivially false.
The parts that need no forcing (König's `c ≠ ℵ_ω`, Sierpiński and Freiling's
darts, Gödel's V = L ⇒ CH, the fair-coin 0–1 law, CH written in 535 symbols,
and more) are kernel-checked in Lean 4: about 10,000 lines and 590 theorems,
with no added axioms; see
[`continuum-hypothesis/lean/`](continuum-hypothesis/lean/).
Start with [`continuum-hypothesis/README.md`](continuum-hypothesis/README.md).

## infinite-size/

Pairing, frequency and exact counting give different answers about the evens.
Which comparisons survive even after the probability of every set is fixed?
Start with [The Axioms of Infinite Size](infinite-size/README.md).
