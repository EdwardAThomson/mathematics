# Lean check of the finite-aleph quotient amalgam

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](../README.md).

This checks the order-theoretic construction in §4 of the
finite-aleph notes from PR #117.
The pinned notes blob is `8cba7bf05c8e6ac84f8300c38c753c44cd85df0c`.
The [Lean file](lean/FiniteAlephAmalgam.lean) checks the compatibility
argument from matching stem signatures to the antichain transfer.
It is a standalone kernel check for that fragment.

## What was checked

| Lean declaration | Paper step |
|---|---|
| `Code.mergeExtends` | On overlap keep the equal stem and unite the old side sets. End-extension and avoidance hold because no stem point is added. Off overlap keep the active entry. |
| `Layer.mergeOverExactPrefix` | Given a specified lower bound for the previously retained fields, construct a valid layer above exactly that bound. The two original allowed-label tests persist under strengthening, and the support of the new layer is the union of the old supports. |
| `exactAmalgamationBase`, `exactAmalgamationAppend` | Start at the specified retained prefix and append the omitted layers in iteration order. Each application retains the specified projection. |
| `signatureCompatibilityImpliesAgreement`, `appendSignatureMatching` | Extending finite-layer partial stem assignments leaves common entries equal. A common signature extension gives the match needed at every appended layer. |
| `compatibleInRawQuotient`, `antichainTransfers` | Choose the retained prefix in the directed lower generic. The common full condition has that exact prefix and therefore belongs to the raw quotient. Any indexed antichain in the quotient would give an indexed antichain in the signatures. |

The condition types and relations are abstract. The layer interface
takes ordinary hypotheses saying that admissibility is monotone under
prefix strengthening and that the specified support and side-size
bounds are closed under pairwise unions. The allowed-label predicate
represents the obligation under the actual prefix. No derivation of
that predicate by the set-theoretic forcing relation is included.
The kernel check concerns the union construction and its consequences
given these hypotheses. There are no added axioms or unfinished proofs
in this file.

The formal check does not supply ground-name normalization or check
that the amalgamating local operations act on the desired ground
codes. The cardinal arithmetic, Δ-system thinning, Easton transfer
through the retained term forcing, and the rest of the finite-aleph
proof remain paper arguments. In particular this check does not certify
that the signature poset has the required chain condition in the
retained extension.

## Reproduction

The runtime was the official Linux x86-64 build of Lean 4.32.2,
commit `f3b06c705e6c85f5314019d5d3baab0fec5b580c`, matching the
repository's `large-numbers/rayo-lean/lean-toolchain` and
`large-numbers/rayo-lean-boolos/lean-toolchain`. The file uses
core Lean and requires no Lake or dependency builds. The existing
Rayo projects concern naming and syntax. This check is separate
from their build targets.

From the repository root, with the pinned executable on PATH:

```sh
lean --version
lean --trust=0 -DwarningAsError=true large-numbers/reviews/lean/FiniteAlephAmalgam.lean
```

The check exited zero with no warnings. An additional run emitted
a compiled `.olean` in a temporary directory. The checked source
has Git blob `3165888f4022dfa7e295834e9feeb437152726f2` and SHA-256
`4e9f768a65fddbb57e995e590a224b2dbccae41042e2150395ace1896eae4bed`.

The file emits these kernel dependency checks:

```text
'FiniteAlephAmalgam.Code.mergeExtends' depends on axioms: [propext]
'FiniteAlephAmalgam.Layer.mergeOverExactPrefix' depends on axioms: [propext, Quot.sound]
'FiniteAlephAmalgam.exactAmalgamationAppend' depends on axioms: [propext, Quot.sound]
'FiniteAlephAmalgam.antichainTransfers' does not depend on any axioms
'FiniteAlephAmalgam.signatureCompatibilityImpliesAgreement' does not depend on any axioms
'FiniteAlephAmalgam.appendSignatureMatching' depends on axioms: [propext]
```
