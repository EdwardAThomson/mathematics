# Independent review of the one-level Jensen naming bound

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](../README.md).

2026-11-28. Review by a separate agent, requested by the author. The clean
proof was read before the research notes. This review does not take the
originating agent's repeated self-audits as evidence.

Reviewed PR #50 at `abbfa8830e56bfabd580617211b6a0fb4bb81720`, whose
`JENSEN-NAMING-UPPER-BOUND.md` blob is
`9e485dc58fdd8f1b9c10bb5a0a9b0fe3bc3e0949`. The local clean proof has that
same Git blob hash. Line references below refer to its 184-line version.
The expanded details checked are research-notes Sections 11.1-11.6.

**Verdict: correct as a paper argument, with the expanded notes included.
No substantive gap was identified in the claimed j(k)=k+1 bound.** In
particular, I did not find a hidden extra quantifier level in canonical
stage recognition or the guarded Levy induction. This is an independent
mathematical review, not a formal verification. The same-level comparison
remains open.

## 1. Canonical construction-stage certificates: correct

Clean proof lines 39-53; notes 11.1. Proposition 6.2 of
[Kanovei-Lyubetsky, arXiv:1408.3901v2](https://arxiv.org/pdf/1408.3901v2)
supplies the Delta_1 graph of the stage sequence. Its Definition 6.1 has
inconsistent active-stage indices; interpreting the active index
consistently, as the draft explicitly does, is the natural reconstruction.

The proposed Sigma_1 certificate works because its witnesses are actual
sets in HC^L. No assertion that an arbitrary coded relation is
well-founded is being smuggled into a bounded check. Supply all levels
L_beta for beta <= kappa, all their satisfaction relations, and the
finite-assignment sets. Successor Def checks must run both ways. With
these supplied sets, formula codes, assignments, elements of a level, and
earlier candidate ordinals are all bounded quantifier domains.

There is no unbounded leastness test: every candidate of smaller height
occurs in the supplied transcript, so Q(kappa) and
`forall beta in kappa not Q(beta)` suffice. A candidate of greater height
cannot defeat minimality. The full ZFC' schema can be tested using axiom
codes in omega and the supplied satisfaction relation. This is truth for
a set model, not a truth predicate for HC.

The prefix check is Delta_1, using Collection in HC to collect its
Sigma_1 witnesses. Pulling those and all transcript witnesses into a
single existential block gives Sigma_1. Nothing here proves or requires
that the global stage relation is Delta_1.

Presentation detail worth making explicit: the supplied finite-assignment
sets must be checked to contain exactly all finite assignments. For
example, supply F_0={empty assignment} and the sequence F_n with the
two-way recursion F_(n+1)=F_n times L_beta. Merely supplying arbitrary
assignment sets would be insufficient. I read the notes' stated
hierarchy/truth verification as including this standard check; it does
not change the complexity or require a new hypothesis.

## 2. Generic restriction and bounded forcing: correct

Clean proof lines 63-99; notes 11.2-11.3. The one-factor predensity
preservation follows from Lemma 6.3 of the cited construction paper by
embedding a predense set into one coordinate of its finite-support
product.

For locally incompatible S,T, the proposed avoiding set is dense: if a
condition R had its entire body inside [S] intersect [T], its pruned tree
would itself be a common extension; otherwise a finite restriction avoids
one of these closed sets. Membership in the avoiding set is absolute by
the finite-level criterion for emptiness of a finitely branching tree.
Consequently this set belongs to the construction model. Preserved
predensity prevents any later common extension of S,T.

Meeting model-dense sets alone is not enough to assert that G intersect
S_alpha is a filter. The draft additionally checks directedness, using
the dense set of common extensions or conditions incompatible with one
of a given pair. With preserved incompatibility this step is sound.

For a bounded formula and names in M_alpha, local positive forcing
therefore transfers to the full generic extension: the two name
evaluations agree, M_alpha[G_alpha] is transitive, and bounded truth is
absolute. Conversely, if local forcing fails, a local strengthening
forces the negation. Its transferred soundness rules out full positive
forcing. This avoids the unjustified claim that every local generic
lifts to a full generic.

The local theory is sufficient. Internally countable S_alpha and the
existing P(omega) give P(S_alpha). Separation gives its regular-open
completion; joins for families present in the model exist. Set recursion
on the transitive closures of the parameter names supplies Boolean
values for bounded formulas. These operations use the stated ZFC'
axioms, without the missing general Power Set axiom.

Existence of a genuine stage plus local satisfaction certificates gives
Sigma_1 positive forcing. The analogous local negative-decision
certificate gives the Sigma_1 complement on valid inputs. All fixed HC
names are eventually captured: their countably many conditions occur
below some stage, and their constructible ranks are eventually below the
heights of the construction models. The draft correctly restricts the
Delta_1 conclusion to valid conditions and names. A globally Delta_1
typed forcing graph would be a stronger and unsupported assertion.

## 3. HC names and Levy hierarchy: correct

Clean proof lines 101-120; notes 11.4-11.5. The hypothesis in
[Schlicht's Bonn notes, Lemma 1.2.2](https://www.math.uni-bonn.de/people/schlicht/2016%20Lecture%20notes%20on%20forcing.pdf)
is P subset of H_kappa, together with regularity and kappa-cc. It applies
to J at omega_1. It gives an HC replacement below the particular forcing
condition. The draft correctly avoids using Lemma 1.2.3, whose stronger
P element of H_kappa hypothesis does not hold here.

Here is the level count independently. Write eligible-name recognition
as A(sigma)=exists u a(sigma,u), and let the bounded forcing relation
have Sigma_1 and Pi_1 presentations F_0^+ and F_0^- on valid inputs.
Then existential Sigma_1 forcing is

```
exists sigma (A(sigma) and F_0^+(p,sigma)),
```

which is Sigma_1. Universal Pi_1 forcing is

```
forall sigma (not A(sigma) or F_0^-(p,sigma)),
```

which is Pi_1. At the next universal step, if F_1 is exists v f,
the expansion is

```
forall sigma forall u exists v (not a(sigma,u) or f(p,sigma,v)),
```

which is Pi_2. Its existential dual is Sigma_2. At later alternations
the Sigma_1 guard is absorbed into the appropriate leading block. There
is no need for agreement between the two base presentations on invalid
names, since the guards remove those cases.

The existential semantic clause needs the maximum principle, not a
pointwise witness choice in one generic extension. Ambient set forcing
provides that principle, and Goldstern's lemma then reduces the chosen
witness name to HC below p. Conversely every eligible name has an HC
value. For universal clauses, a counterexample in any generic extension
has such a replacement below a stronger condition, which suffices.

HC in any ambient ZFC universe satisfies full Collection: an HC domain
is countable, and a countable collection of HC witnesses remains HC.
Thus the proposed Levy normal forms are available, including moving
bounded universal quantifiers past existential blocks by Collection.
The argument does not posit a forcing theorem internal to HC, or higher
elementarity of the stage models.

## 4. Parameter removal and the final count: correct

Clean proof lines 124-170; notes 11.6. For fixed k >= 1, uniform truth
for liberal Sigma^1_k syntax is Sigma^1_k. Normalization may change the
sizes of the input formulas; that is harmless here because the original
syntax and its original size are coded in the fixed universal predicate.
Uniform arithmetic truth at the bottom is Delta^1_1, and its appropriate
presentation is absorbed into the last set-quantifier block. There is
no assertion that unrestricted arithmetic truth is arithmetic.

Unique naming combines Sigma^1_k truth and Pi^1_k uniqueness, so Bad_k
and R_k are indeed Delta^1_(k+1). Number quantifiers do not add a liberal
projective level. The HC/projective correspondence used here is stated
in [Kanovei-Lyubetsky, Mathematics 11 (2023), Section 17, equation (1)](https://www.mdpi.com/2227-7390/11/11/2517).
It must be applied in the extension first, as the draft does. The two HC
presentations, the forcing lemma, and the Delta_1 check-name map give
Delta_k recognition of top-forced eventual bounds in L.

The bounding ingredient is supported by the exact construction: the
paper's Lemmas 4.4 and 6.4 give finite covers after simultaneous capture
of deciding antichains; Corollary 6.5 gives ccc. One useful expansion of
the clean proof is that a finite tree cover makes those finitely many
antichain conditions predense below the covered tree. Indeed a finite
closed cover of any stronger tree's body has a member containing a
relative open piece, giving a finite restriction below that member.
Thus taking the maximum of the corresponding decided values really
gives a forced bound, rather than merely a bound on selected branches.

Bounding supplies dense conditions with ground eventual bounds. A
countable maximal antichain of these conditions and
g(n)=max_(i<=n) g_i(n) supply a bound forced by the top. For a generic
meeting p_i, only the finitely many n<i and the local eventual cutoff
need be discarded. This is exactly why the theorem permits a cutoff
depending on the generic while keeping its selected function and C_k
independent of the generic.

The good-initial-segment property needed for least selection is
explicitly recalled in the proof of Theorem 22.1 of
[Kanovei-Lyubetsky, arXiv:1702.03566](https://arxiv.org/pdf/1702.03566).
Using its Delta_1 initial-segment map, rather than only the Delta_1
binary ordering relation, keeps minimality bounded and Good_k Delta_k.
Restrict candidates to functions omega to omega. Existential projection
of Good_k to g(n)+1 is Sigma_k over HC, hence Sigma^1_(k+1) over L.
Inserting bin(n) once gives the asserted logarithmic budget.

## Disposition

- **Correct:** the Sigma_1 canonical-stage certificate, local bounded
  forcing on its valid domain, guarded Levy preservation, and final
  j(k)=k+1 accounting.
- **Fixable presentation omissions:** explicitly checking exhaustion of
  the supplied assignment sets; spelling out finite cover to predensity;
  and adding a sentence about universal truth for liberal syntax with
  unrestricted arithmetic depth. None requires an extra quantifier level.
- **Wrong steps identified:** none in the reviewed clean proof read with
  its expanded notes.
- **Remaining mathematical question:** removing the extra level for the
  same-level comparison with linear size rescaling. This review supplies
  no result on that question and no claim that the extra level is necessary.

No original proof, research-note, or PR files were edited by this reviewer.
