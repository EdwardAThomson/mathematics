# The kappa(R) table

The [plan](PLAN.md) asks whether the number of bits needed to specify
a rulebook predicts how quickly the biggest nameable number grows.
[Methodology](METHODOLOGY.md) sets out the proposed experiment. We would
like to measure a parser and interpreter in Binary Lambda Calculus (BLC),
with the input supplied separately. The available evidence falls short
of that goal in several ways.

- An exhibited interpreter supplies an upper bound on the shortest
  description in that encoding. A rough engineering estimate has no such
  guarantee.
- A record program that produces a particular result need not contain a
  reusable interpreter. We use these examples as landmarks only. Inferring
  an interpreter bound would require showing how the program handles
  arbitrary legal inputs, including any extra code needed for that task.
- Even an exact byte count depends on the agreed base language. A fixed
  translation overhead can matter a great deal for a small example.

The [original working table](https://github.com/EdwardAThomson/mathematics/blob/6f1531ca47330378f944a3520fcecf32ff6eaabb/large-numbers/KAPPA-TABLE.md)
and [phase findings](FINDINGS.md) preserve the earlier estimates and
inferences. The evidence labels here supersede the original price ordering.

## The table

| System | Question or growth landmark | Evidence in BLC bits |
|---|---|---|
| Two-symbol Turing machines | Busy Beaver | 200–600, rough estimate for a simulator |
| Binary Lambda Calculus | Universal computation | [232-bit self-interpreter](https://tromp.github.io/cl/Binary_lambda_calculus.html), or zero if the interpreter is supplied |
| Single-row Bashicu matrices | ε₀ comparison | 111, related Goodstein landmark only |
| Multi-row Bashicu matrices | Two-row fragment studied separately, full ordinal open | 331, record program |
| Loader-style construction | Typed terms and normalization | 1,850, Loader milestone |
| First-order set theory | Rayo-style truth naming | No comparable general interpreter measurement |

See [the BLC milestones](phase0/c-pole-position.md) and [the transcript
comparison](phase0/d-byte-crosscheck.md) for the numerical sources.

## Row derivations

### Turing machines (Busy Beaver)

kappa charges for a **universal-TM simulator** written in BLC: the decoder for
a k-state 2-symbol transition table, the single-step function (read / write /
move / change state), the halt test, and the output readout (count of 1s, or
step count for the S variant). The specific machine's table, and the state
count k that Busy Beaver treats as its budget, are **n, not kappa**
(`METHODOLOGY.md` 2.1). Growth is uncomputable by the Radó (1962) diagonal
argument recorded in `BN-function.md` Section 6.

No single canonical BLC universal-TM artifact is recorded in Phase 0, so this
entry is an **order-of-magnitude estimate**, not a measured artifact: a UTM
simulator is the same kind of object as the BLC self-interpreter (Row 2, ~232
bits) and modestly larger, because it must additionally carry tape and
table-lookup machinery. Hence ~200-600 bits. Choice **C7** matters here: under
this note's BLC meta-language the row is emphatically **not** kappa ~ 0. The
"TM computation is the meta-language's own primitive" convention floated in
`PLAN.md` Phase 1 would zero this row out, but that convention is only valid
for a UTM meta-language, which was rejected in Phase 1 (`METHODOLOGY.md` C7).

### lambda calculus / BLC

[Tromp's 232-bit interpreter](https://tromp.github.io/cl/Binary_lambda_calculus.html)
is a concrete program. Counting it charges BLC for its own interpreter.
If we give everyone a BLC interpreter at the outset, that same capability
costs zero additional bits. This is convention C2. State the convention
before comparing any prices.

### single-row BMS

An interpreter would need a matrix decoder, expansion rule and output
convention. The 111-bit Goodstein example is a point of comparison for
growth. We have no separately measured single-row interpreter.

### multi-row BMS

The 331-bit milestone is evidence about a compact program. The full
system's growth classification also requires care. The earlier comparison
used two labels, ψ(Ω_ω) and PTO(Z₂).

**Correction from the `LADDER.md` audit (Aug 2026):** both earlier labels
overstate what is proven. The psi(Omega_omega) figure is the proven bound for
the *2-row fragment* only (p進大好きbot's 2018 pair-sequence proof); the full
system's ordinal is simply open, with no proven value and no rigorously stated
conjecture, and "PTO(Z_2)" is community aspiration. Moreover BMS versions
BM1-BM3 were each refuted (explicit non-terminating inputs), and termination
of the current BM4 rests on one unrefereed 2023 preprint (arXiv:2307.04606).
See `LADDER.md` rung 5 for the full audit. The growth-rate column should be read as "at least
psi(Omega_omega)-class (2-row fragment), full system open".

### System F / Calculus of Constructions (Loader's number)

kappa charges for a **type-checker**: the term/type parser, the typing rules
(abstraction, application, type abstraction, and the dependent product for CoC),
and the normalization/readout that turns a strongly-normalizing typed term into
its numeral (`METHODOLOGY.md` 2.4). Concrete artifacts: `loader.c` and its ports,
including the 569-byte Julia port by eaglgenes101 recorded in
`phase0/c-pole-position.md` (that 569 is ASCII bytes in a different language, a
real exhibited size but not directly a BLC-bit figure). The BLC-native anchor is
[Tromp's 1,850-bit milestone](https://tromp.github.io/blog/2026/01/28/largest-number-revised).
The interpretive machinery required for arbitrary expressions remains
unpriced.

### first-order set theory (Rayo's function)

A syntax parser and a mathematical definition of satisfaction can be
specified compactly. Granting access to truth in the intended universe
is a different assumption. The [Lean source measurement](RAYO-EXPLAINER.md#what-did-the-90-lines-measure)
does not close this gap.

## What the column does and does not support

Short interpreters already suffice for universal computation. A new
interpreter can change what fits in a small budget without changing the
class of computable functions. The examples do not establish a general
law, a ranking of minimum prices, or the impossibility of a law under
other assumptions. The logarithmic comparison in [section 3 of the
ladder](THE-LADDER.md#3-why-there-is-no-top) concerns the length of a
message in a stronger language once that language is available.

## The diagonalization family: a second axis (proof-theoretic commitment)

Added after the B0/B1/B3 (Boolos fork) and R0 (Rayo fork) work — see
`BOOLOS-B0-WELLDEFINEDNESS.md`, `BOOLOS-B3-PAPER-VERIFICATION.md`,
`rayo-lean-boolos/BOOLOS-B1-B3-REPORT.md`, `RAYO-R0-WELLDEFINEDNESS.md`, and
`RAYO-GROWTH-RATE.md` (the growth-side companion: it shows the two rows below use
the *same* naming mechanism, so the growth gap is due entirely to the
naming-predicate strength this section contrasts).

**Unit warning.** The rows below are **not** BLC-bit measurements and do not
belong in the table above; merging them would be a category error, the same one
`RAYO-EXPLAINER.md` already flags for its 90-line Lean source measurement. Their natural
unit is the **proof-theoretic strength of the metatheory a system's naming
predicate requires** — a different axis from BLC interpreter length. They are
recorded here because that axis turns out to be the one that moves within the
self-reference/diagonalization family, and it speaks directly to the Phase 4
question.

Both systems define naming by *diagonalization/self-reference over a
satisfaction-or-provability predicate*, not by ordinal notation or raw TM/BLC
power. What separates them is **which predicate, and how strong a background it
needs to exist**:

| R (diagonalization family) | naming predicate | metatheory it requires | growth of BN(R,·) | status |
|---|---|---|---|---|
| PA and related theories | Proof that a formula uniquely names a numeral | Consistent, computably axiomatized theory extending the required weak arithmetic | Between two output Busy Beaver bounds at rescaled inputs | [Lean theorem busy_beaver_sandwich](rayo-lean-boolos/RayoBoolos/HardWire.lean), [report §9](PROVABLE-NAMING-REPORT.md) |
| FO set theory (Rayo) | truth-naming via `Sat` — **not** first-order expressible (Tarski) | **MK-strength**: an impredicative second-order background / a truth predicate for V (`Con(ZFC)`-grade) | uncomputable; dominates every function whose totality the theory proves | R0 verdict (paper): well-defined **only** relative to that commitment; trivializes without it |

**Correction, 2026-11-24.** This section originally placed the Boolos/PA row
at `ε₀`-class growth and read the pair of rows as a second mechanism landing
on the ordinal ladder. That is wrong: `ε₀` was the first lower bound proved,
not the function's size. `BoolosBig_PA` dominates every computable function
(`RayoBoolos/Minimization.lean`) and is Busy-Beaver class
(`BOOLOS-IS-BUSY-BEAVER-CLASS.md`). The paragraphs below are rewritten
accordingly.

**What changes when the naming rule changes?** In the provability
example the proof can be arbitrarily long. We charge for the naming
formula. The [Lean definition of BB](rayo-lean-boolos/RayoBoolos/BusyBeaver.lean)
takes the largest output on input zero of halting programs whose code
number is bounded by the argument. BBtime tracks a running-time variant.
The sandwich theorem uses BB.

Rayo's construction asks about truth in a universe of sets. The
[ladder](THE-LADDER.md) explains why that changes what can be said.
[Assumption cost](ASSUMPTION-COST-SCALE.md) explores the distinction
between justifying termination and granting a body of truths.
