# Continuum hypothesis

Does the continuum hypothesis (CH) have a real answer, or does the fact
that forcing can make it true or false mean there is nothing to be right
about? Two notes, written 2026-12-04.

| what | where |
|---|---|
| plain-language essay: why CH floats (power sets, socks and boots, what holds without exotic machinery, what measure says) | [`WHY-CH-FLOATS.md`](WHY-CH-FLOATS.md) |
| technical review: forcing, the price of each value of the continuum, CH restricted to what can be named, every claim labelled | [`DOES-CH-HAVE-AN-ANSWER.md`](DOES-CH-HAVE-AN-ANSWER.md) |
| the Lean formalisations: about 10,000 lines and 590 theorems, kernel-checked, with build receipts and no added axioms; what is and is not in Lean | [`lean/`](lean/) |
| all the working notes and proofs (the price list, compression, Freiling's darts, nameable ultrafilters, numerosity, and more), with referee reports and scripts | [`proofs/`](proofs/) |

[Part II](PART-II.md) explains what the price list can tell us about the continuum and where the finite argument stops.

**The short answer.** Every part of CH that a person could test is
settled cheaply: sets of reals you can build step by step (Borel and analytic sets) obey
CH, rules of the same kind obey the anti-CH intuition (Freiling's darts),
and nothing finite depends on it. What stays open is a question about collections that the
Power Set and Choice axioms declare without building. Measured by how
complicated a statement must be to force each answer, CH is the only
cheap value of the continuum, and every alternative costs the same; that
favours CH only under a preference for smallness.

**Other rulers: measure and numerosity.** Cantor's way of comparing sizes
(pairing off) is not the only one, and CH looks different under the
others. With *measure* (length), the natural version of CH asks whether
every set smaller than the continuum has length zero; CH implies it, but
it also holds in universes where CH fails, and it can fail. Giving every
set a length refutes CH, at the price of a large cardinal. With
*numerosity* (part–whole counting, where a proper part is always
smaller), the literal CH is trivially false: the whole numbers plus one
extra point sit strictly between the whole numbers and the reals.
For a comparison of these counting rules, see [The Axioms of Infinite Size](../infinite-size/README.md).

The weak triangle has proportion (standard part) ½. Including the diagonal
gives N(N+1)/2 pairs out of N², so the exact ratio is ½ + 1/(2N).
For infinite N the extra term is infinitesimal. See §6 of the essay and
[`proofs/NUMEROSITY-AND-CH.md`](proofs/NUMEROSITY-AND-CH.md),
[`proofs/TWO-NOTIONS-OF-SIZE-AND-CH.md`](proofs/TWO-NOTIONS-OF-SIZE-AND-CH.md),
[`proofs/RANDOM-REAL-AND-ULTRAFILTERS.md`](proofs/RANDOM-REAL-AND-ULTRAFILTERS.md).

**The project's view.** The project leans to CH being meaningless as a
question with one true answer: the axioms are chosen by people. The
mathematics around the question is solid, and it is what these notes
study.

**Lean.** The parts of this work that need no forcing are kernel-checked
in Lean 4 with Mathlib: König's theorem that the continuum is not `ℵ_ω`;
Sierpiński's equivalence and Freiling's darts (¬CH iff the dart axiom,
with the two iterated integrals of a Sierpiński set computed); Gödel's
constructible universe built inside Mathlib, with V = L ⇒ CH; the 535-symbol
sentence meaning CH; the fair-coin 0–1 law behind the random-real results;
the finite shadows of CH; and several combinatorial steps of the forcing
notes. The forcing arguments themselves, including every pricing route,
are not in Lean, because Mathlib has no forcing. See
[`lean/README.md`](lean/README.md) and
[`lean/LEAN-COVERAGE.md`](lean/LEAN-COVERAGE.md).

**Status.** "Refereed" in this folder always means refereed by AI. No result here has been checked by a human referee. Results
the project proved itself are labelled *paper* (checked by the author
only) or *AI-refereed* (checked by an independent AI reviewer). All the working notes
behind them, with their history, are in `proofs/`. This work grew
out of the naming project in [`../large-numbers/`](../large-numbers/).
