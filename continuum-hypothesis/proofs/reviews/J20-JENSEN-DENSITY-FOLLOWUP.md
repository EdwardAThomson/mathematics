# Jensen density of Q after J20

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](../README.md).

2026-11-30. Paper research follow-up to the
[J20 report](reports/J20-PR50-jensen-density.md). The
[Jensen notes](../JENSEN-NAMING-RESEARCH-NOTES.md), §§22–26, were read on
main at `ccbb16c66a83071d79bdbfb142f50bb1771e607e`. This follows the parameter-free trace approach using
the single-real Jensen forcing of [Kanovei–Lyubetsky, arXiv:1408.3901v2,
Definition 6.1](https://arxiv.org/pdf/1408.3901v2). The arguments below
have not had a separate referee check. Density of Q remains open.

Write J for the single-real forcing, U_λ for its canonical stage families
and P_λ for the union of U_ξ over ξ<λ. Use the extension selector S and
ground functions M_d of §§22 and 26.2. In particular q belongs to Q if
some d,b satisfy

```text
q forces forall e>=b forall m (S(e,m) implies m < check(M_d)(e)).
```

For each e, M_d(e) is a finite integer and is nondecreasing in d.

## An obstruction to using definable conditions as actual traces

Suppose p is a J-condition whose tree is singled out in every single-real
Jensen extension by a fixed parameter-free Σ¹₃ formula D(P). In particular
this hypothesis holds for every clopen tree in U_0, with its finite
description written directly into an arithmetic formula. Then for
arbitrarily large syntax codes e the actual possible-value relation

```text
R_p(e,m) iff some t<=p forces S(e,m)
```

has **every** natural number in its e-fiber. Consequently p is outside Q.

To see this, fix the formula saying that there are P,a such that D(P),
a is the Jensen generic real, a belongs to [P], and the first right turn
of a through the successive splitting nodes of P has index m, starting
at zero. The branch and first-turn tests are arithmetic in P,a. In the
forcing extension, the Jensen generic predicate is Π¹₂ (the source's
Corollary 7.2), and there is just one such real (as used in the original
selector). The formula is therefore Σ¹₃ by closure under finite
conjunction and leading existential real quantifiers. It gives at most
one m in each extension. Its free output is a number, and the tree
identifier occurs as a bound witness with a fixed defining formula.

For each m, take the restriction of p that follows m left turns and a
right turn. Every such restriction exists by perfectness and belongs to
J by the restriction closure of the stage families. A generic containing
it has exactly first right turn m. Thus any code of the formula gives
S(e,m) under this restriction, since the selector preserves singleton
sections. Arbitrarily many distinct codes are obtained by inserting
increasingly many arithmetic tautologies in the original syntax. Their
actual codes are unbounded, while each still permits every m below p.
For any proposed d,b one of those e is at least b and a restriction
forces m≥M_d(e). This excludes p from Q.

The conclusion applies to the exact local trace at p. Even with a
parameter-free tree identifier, those fibers need not be finite at any
polynomial width. In fact every U_0 tree has the obstruction. This does
not exclude a stronger condition with a tree lacking such a name, and
does not give a cone in which all D_(d,b) of §22.5 are dense. For example,
the particular input coding the first right turn can be settled by going
below one chosen finite restriction.

## A criterion using entire canonical stages

The following conditions are equivalent, using Lemmas 4.4, 6.3 and 6.4
and Corollary 6.5 of the same source, restricted to one coordinate.

1. Q is dense in J.
2. Some whole canonical family U_λ is contained in Q.
3. Every U_λ is contained in Q from some λ onward.

For 1⇒3, first note that Q is downward closed. Take a maximal antichain A
in J contained in Q, using density, and use ccc to make A countable.
Reflect A and the old-stage forcing as in Lemma 6.4 and the proof
of Corollary 6.5. Choose a reflection stage μ beyond the countably
many stage indices of A and late enough that A belongs to L_μ. At
this stage A is predense in P_μ. For every λ≥μ, the model M_λ=L_κ
has height above λ, so A is in M_λ. Predensity persists at each stage
by the density-preservation argument of Lemma 6.3. At limit stages
every old condition occurs at an earlier stage.

Take λ sufficiently large and u in U_λ. By Lemma 4.4, [u] is contained
in a union of finitely many [a] for a in A. In restriction-closed
perfect-tree forcing, if a generic branch belongs to [a] for a ground
condition a then its filter contains a. Indeed conditions extending a
or having bodies disjoint from [a] form a dense set: if a tree is not
contained in a, pass to a restriction along a node outside a. A generic
containing u thus contains one of the finitely many covering conditions.
Take the maximum d and maximum b of the witnesses for those covering
conditions. This works uniformly below u since M_d is nondecreasing
in d, so u belongs to Q.

For 3⇒2, take any sufficiently late λ. For 2⇒1, U_λ is predense in J
(Lemma 6.3). Every p is compatible with some u in U_λ, and a common
refinement belongs to Q by downward closure.

In particular, to refute density it would be enough to exhibit bad
trees in U_λ at arbitrarily late stages. A single bad tree, or bad trees
at only boundedly many stages, does not meet this criterion. The
obstruction above shows why stage zero cannot witness density, but gives
no family of bad trees at unboundedly many stages.

## Stopping point

The construction still has to supply coverage or failure at late
stages. For the positive route, the criterion permits working at one
whole predense family. Neither the finite-front lemma nor identifying
a definable tree gives the required eventual parameter-free upper
comparison there. For the negative route, no argument here places bad
trees at unboundedly many canonical stages. The one-level theorem and the
same-level comparison status are unchanged.
