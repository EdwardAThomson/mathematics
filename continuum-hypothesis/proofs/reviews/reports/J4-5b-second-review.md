# J4 second review — item 5b and link L2

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](../../README.md).

15 December 2026 · Codex · base main `aff8473fb8c0f00af4457139d9b84b87286d43c5`

**Verdict — FIX supplied on paper.** The [original report](J4-PR54-main-chain-b.md)
identified the right forcing principle. The new [§7f](../../CH-AS-COMPRESSION.md)
proves it directly. I wrote and checked the replacement in this pass.
Independent review of that proof and formal verification remain outstanding.

## What needed checking

[Schilhan, Theorem 3.4](https://arxiv.org/pdf/2506.15308#page=7)
uses homogeneity to move an existential assertion from a condition to
the top. Definition 2.5 requires closed sets with perfect fibres.
Fact 2.6 supplies continuous reading of names. Applying it to obtain
continuous fibres of the refined condition would require an argument
relating those fibres to the original ones. Compactness would give
closed image once the continuous map is constructed. This review
leaves that particular construction unverified.

## Checks on the replacement

| Test | Finding |
|---|---|
| Successor, including a tree depending on earlier generics | Both conditions are compared in one cone extension using the same interpreted tree. Inverse splitting applies under the stronger prefix even if the name is invalid elsewhere. |
| Direction of translation | The prefix map goes from the full forcing to the cone. Restrict ambient names to the cone before applying inverse translation. Simply deleting pairs outside the cone could lose a condition weaker than the cone top. |
| Representatives | Mutual extension gives the same local forcing relation. Literal equality of names and a unique syntactic union at a limit are unnecessary. |
| Limit of countable cofinality | Successor restrictions determine the order. Appending names over equivalent prefixes realises the coherent classes. |
| Limit of uncountable cofinality | Coherence alone would allow uncountably many active entries. The explicit support bound in each direction excludes this. |
| Ground parameters | The check name for the old reals denotes exactly that set in either extension. A claim mentioning a particular generic real would need a separate argument. |

## Scope

This discharges the proof-writing request in [Theorem A, L2](../../J1-STATUS-AND-CONDITIONAL-THEOREM.md).
The original J4 findings on 5a and 5c stand. Item 4b remains bypassed
on the current route. This pass does not recheck the fusion argument,
restore Lemma 49, or decide Question F or F6′. The proof uses no
result from PR #217.
