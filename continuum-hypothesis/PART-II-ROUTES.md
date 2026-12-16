# What a route to a continuum value establishes

Write c for the cardinality of the reals. CH says c = ℵ₁. For the alternatives below, a proposed route to a target κ supplies a parameter-free sentence A of complexity Π²₁ with two obligations.

1. **Implication.** ZFC proves that A implies c = κ.
2. **Relative consistency.** If ZFC is consistent, so is ZFC + A.

The first condition alone would admit a contradiction. The second alone would admit a sentence silent about c. Together they give an upper bound on the logical price of specifying κ. A lower bound needs a separate argument. See [the technical review, §3](DOES-CH-HAVE-AN-ANSWER.md) for the comparison with CH.

## Where the index matters

| Target | Scope and evidence |
|---|---|
| ℵ_n for each fixed finite n ≥ 2 | [Finite routes](proofs/CH-PRICE-BOTH-SIDES.md). Paper arguments with AI review. The cases n = 2, 3, 4 and the general construction for n ≥ 5 have separate review histories. |
| ℵ_ω | Impossible in ZFC. The [Lean collection](lean/README.md) includes this obstruction. |
| ℵ_{ω+1} | [First successor](proofs/ALEPH-OMEGA-PLUS-ONE-ROUTE.md) and [Lemma M](proofs/LEMMA-M-ALEPH-OMEGA-PLUS-ONE.md). Paper argument with two AI reviews. |
| ℵ_{ω+n} for each fixed finite n ≥ 2 | [Finite extension](proofs/FINITE-SUCCESSORS-AFTER-OMEGA.md). Candidate paper argument with one AI review. Independent checking of inherited inputs remains outstanding. |

### Why the limit fails

If the reals had size ℵ_ω, we could write the binary sequences as a countable union of families F₀, F₁, …, each smaller than c. Partition the natural numbers into disjoint infinite blocks B₀, B₁, …. There are c binary patterns on Bᵢ. The restrictions of Fᵢ realise fewer than c of them. Choose a missing pattern for each block and join the patterns. The resulting sequence belongs to none of the families. This is the countable-cofinality obstruction in this case.

### Why the next step needs a different construction

The finite extension note uses d = n − 1. Its first new case, d = 1, therefore targets ℵ_{ω+2}. In the constructible ground model L, the countable subsets of μ = ℵ_ω number only ℵ_{ω+1}. Indexing distinct countable subsets of μ cannot by itself supply ℵ_{ω+2} labels.

The proposed construction uses initial segments of the preceding layer’s generic subsets of ω₁ to form an almost-disjoint family. This supplies a way to code clubs at the next level. Stationarity tests constrain the new markers. These steps belong to the consistency argument. On the implication side the sentence must also exclude smaller values, by ruling out a coded census of the reals of size at most ℵ_{ω+d}. See [the construction](proofs/FINITE-SUCCESSORS-AFTER-OMEGA.md) for the additional tests and preservation obligations.

Each fixed d gives its own sentence. There is no final finite step at which to read off a limit construction. In particular the same countable-cofinality obstruction rules out ℵ_{ω·2} itself. The [separate argument for ℵ_{ω·2+1}](proofs/OMEGA-TIMES-TWO-PLUS-ONE.md) needs its own hypotheses and checks.

The forcing arguments here are paper arguments. AI review does not amount to human peer review or kernel verification. This guide introduces no new forcing result.
