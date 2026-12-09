# Do second-order naming records differ between universes?

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](README.md).

Written 2026-11-28. A follow-up to `AXIOMS-THAT-DECIDE-CH.md` §4a, which shows
that CH can never change, or help prove, a second-order naming fact. Here the
question is which changes of universe *do* move second-order records, and by
how much. It is the second-order counterpart of `CH-AND-NAMING.md` §3a, which
does the same at third order.

Setting as in `SECOND-ORDER-RUNGS.md` §1: liberal `Σ¹_k` formulas of `ℒ₂`,
node-count size, numerals `bin(n)` of size at most `6·log₂(n+2)`. For a
universe `W`, `N_k^W(n)` is the largest number named by a `Σ¹_k` formula of
size `≤ n`, with truth in `(ℕ, 𝒫(ℕ)^W)`. `N_{Z₂}^W` is the same with any `ℒ₂`
formula (full second-order naming).

Tags as elsewhere: **[checked]** read in the named source, **[classical]**
cited from memory, **[paper]** argued here, not independently checked.

## 0. In plain language

- **Adding a Cohen real to `L` changes no second-order record growth.** I
  guessed the opposite on 2026-11-27, and the guess was wrong.
  The new universe can describe `L` from inside. But `L` can also describe
  the new universe from outside, through the forcing relation. So each
  side's naming at every level fits inside the other's, up to a constant
  factor in symbols (§1).
- **A universe containing `0#` out-names all of `L`'s second-order naming
  with one level.** `0#` is a single set of whole numbers that encodes
  every truth about `L`, and it has a short definition. So a universe that
  contains it names, at the `Σ¹₃` level and with a logarithmic description
  budget, a number bigger than anything `L` names at *any* second-order
  level (§2).
- **Both comparisons can be realized with CH on both sides**, using
  `L[0#]` for the zero-sharp example. This fits Proposition A of the CH
  survey. What moves the record is not new sets of numbers as such. It is
  new sets of numbers that carry *information about the old universe*
  together with a short definition. A Cohen real carries none; `0#`
  carries everything.

- **Jensen's real is the test case in between (§2a).** It is generic like a
  Cohen real but has a short definition like `0#`. A universe containing it
  names at least as well as `L`. It names at most one level better:
  `N_k^{L[a]}` is eventually below `N_{k+1}^L` with a logarithmic budget,
  by the general theorem of `JENSEN-NAMING-UPPER-BOUND.md` (PR #50,
  **[paper]**, from a separate Codex session). Whether it gains anything at
  the *same* level is open. The Cohen method doesn't apply, because it
  needs homogeneity, and a definable generic real can't have that.

| pair of universes | CH on both sides? | new sets of numbers? | second-order records |
|---|---|---|---|
| `L` vs `L[G]`, `G` collapses ω₂ to ω₁ | yes | none | identical (same reals) |
| `L` vs `L[c]`, `c` a Cohen real | yes | yes, generic | same growth at every level (§1) |
| `L` vs a universe with `0#` | yes, for `L[0#]` | yes, and it codes `Th(L)` | `Σ¹₃` there beats every level of `L` (§2) |

The first row is `CH-AND-NAMING.md` Proposition 6, where the third-order
records do differ.

## 1. A Cohen real changes nothing at the level of growth

**Theorem 1.** Let `c` be Cohen-generic over `L`.

1. For `k ≤ 2`, `N_k^L = N_k^{L[c]}` exactly.
2. For every `k ≥ 1` there is a constant `C` with
   `N_k^{L[c]}(n) ≤ N_k^L(C·n + C)` for all `n`.
3. For every `k ≥ 3` there is a constant `C` with
   `N_k^L(n) ≤ N_k^{L[c]}(C·n + C)` for all `n`.

The same holds for `N_{Z₂}` in both directions.

*Proof of 1.* `Σ¹₁`, `Π¹₁` (Mostowski) and `Σ¹₂`, `Π¹₂` (Shoenfield)
sentences with number parameters have the same truth value in `L` and
`L[c]`. **[classical]** "`φ` names `m`" is a conjunction of one `Σ¹_k` and
one `Π¹_k` sentence (`AXIOMS-THAT-DECIDE-CH.md` §4a), so for `k ≤ 2` the
naming relation is literally the same. ∎

*Proof of 2: `L` describes `L[c]` through the forcing relation.* Cohen
conditions are finite binary strings, coded by numbers. Every set of
numbers in `L[c]` is `τ^c` for a *nice name* `τ` in `L`, a set of pairs
(number, condition), which is itself a set of numbers. Define `p ⊩ ψ` for
`ℒ₂` formulas `ψ` in negation normal form, with names for set variables,
by the usual recursion:

- `p ⊩ t ∈ τ` and `p ⊩ t ∉ τ` are arithmetic in `τ`;
- `p ⊩ A ∧ B` iff `p ⊩ A` and `p ⊩ B`;
- `p ⊩ A ∨ B` iff every `q ≤ p` has some `r ≤ q` with `r ⊩ A` or `r ⊩ B`;
- `p ⊩ ∃y A` iff every `q ≤ p` has some `r ≤ q` and `y` with `r ⊩ A(y)`,
  and `p ⊩ ∀y A` iff `p ⊩ A(y)` for every `y`;
- `p ⊩ ∃X A` iff every `q ≤ p` has some `r ≤ q` and nice name `τ` with
  `r ⊩ A(τ)`, and `p ⊩ ∀X A` iff `p ⊩ A(τ)` for every nice name `τ`.

Condition quantifiers are number quantifiers, and set quantifiers become
set quantifiers over names. So for `ψ ∈ Σ¹_k`, "`p ⊩ ψ`" is a `Σ¹_k`
formula over `(ℕ, 𝒫(ℕ)^L)`, of size at most `C·|ψ| + C`. **[paper; the
forcing theorem for this recursion is classical]** Cohen forcing is weakly
homogeneous, so a formula with only number parameters is decided by the
empty condition: `L[c] ⊨ ψ(m)` iff `L ⊨ (∅ ⊩ ψ(m))`. **[classical]** Hence,
if `φ` names `m` in `L[c]`, then `θ(x) :≡ (∅ ⊩ φ(x))` names `m` in `L`. ∎

*Proof of 3: `L[c]` describes `L` from inside.* Let `Constr(Y)` be the
`Σ¹₂` formula for "`Y` is constructible" (`AXIOMS-THAT-DECIDE-CH.md` §4a).
Translate the liberal formula recursively on its syntax tree. Copy any
subtree already in `Σ¹₂` or `Π¹₂` in place. Otherwise translate its children
once each. For a translated child `B`, replace the corresponding set
quantifier by `∃X (Constr(X) ∧ B)` or `∀X (¬Constr(X) ∨ B)`. Keep the other
connectives and number quantifiers.

The initially free set parameters are constructible. The guards ensure
the same for the free set parameters of each copied subtree, so Shoenfield
absoluteness applies there, including with number parameters. Induction
then gives agreement between the original formula in `L` and the
translation in `L[c]`.

For the complexity bound, induct simultaneously on the liberal `Σ¹_i`
and `Π¹_i` formation rules. Subtrees at level at most two are copied.
At level `i ≥ 3` both classes contain the level-two guard formulas and have
the required connective and number-quantifier closure. The allowed set
quantifier introduction is preserved, and any inherited opposite-class
subtree is handled at the preceding level. Each guard adds a fixed number
of nodes, giving linear size. For full `ℒ₂`, one can instead guard every set
quantifier by ordinary relativization, again with linear size. ∎ **[paper]**

**What this says.** Adding a Cohen real to `L` creates a new set of numbers
without creating any new *naming power*. That is because the generic real
is "information-free": every fact about `L[c]` that a sentence can state
is already decided in `L` by the forcing relation. Part 2 holds over any
ground universe `V`, not only `L`. Part 3 used that `L`'s sets of numbers
are definable in `L[c]`, which is special to `L` and similar inner models.

A related fact: second-order truth of `L`, the set `Th²(L)` of true
`ℒ₂` sentences about `(ℕ, 𝒫(ℕ)^L)`, is itself a set of numbers in `L`, so
it is in `L[c]` too. But `L[c]` cannot define it in `ℒ₂` without
parameters. If it could, Part 2 would turn that into a definition inside
`L`, against Tarski's theorem. **[paper]** Having the real is not enough;
the universe has to be able to *name* it. That is exactly what changes in
§2.

## 2. `0#` out-names all of `L` with one level

**Background.**

- If `0#` exists, then `{0#}` is a `Π¹₂` singleton: there is a `Π¹₂`
  formula `Sharp(Y)` satisfied by `0#` and nothing else. **[checked: Sy
  Friedman, "The `Π¹₂`-singleton conjecture: an introduction", Logic
  Colloquium '88 (1989), item 8]** So `0#` is `Δ¹₃`.
- `0#` is the set of (codes of) formulas true in `L` of increasing
  sequences of indiscernibles. The formulas with no indiscernible
  parameter are exactly the true sentences of `L`, so `Th(L)` is
  computable from `0#`, by a fixed algorithm. **[classical]**
- `0#` exists if there is a measurable cardinal, and it is not in `L`.
  **[classical]** `L[0#]` satisfies ZFC and GCH (as does every `L[x]` for
  a set of numbers `x`). **[classical, from memory]**

**Theorem 2.** There is a constant `C` such that in every universe `W` in
which `0#` exists,

```
N_3^W( C + 6·log₂(n+2) ) > N_{Z₂}^L(n)     for every n.
```

In particular `N_3^W` eventually dominates `N_k^L` for every `k`, and does
so after the argument is shrunk to its logarithm. So `N_3^{L[0#]}` beats
every second-order naming function of `L`, and both universes satisfy CH.

*Proof.* "The `ℒ₂` formula `ψ` names `m` in `L`" is the set-theoretic
sentence "`(ℕ, 𝒫(ℕ)) ⊨ ψ names m`" evaluated in `L`. Its code is a
computable function of `(ψ, m)`, so the relation is computable from `0#`.
Let `A(Y, x, n)` be the arithmetic formula: "`x = 1 + M`, where `M` is the
largest `m` such that, for some `ψ` with `|ψ| ≤ n`, the code of
'`ψ` names `m`' is in `Y` (and `M = 0` if there is none)". There are
finitely many `ψ` of size `≤ n`, so the maximum exists, and "largest"
is said with number quantifiers. Put

```
χ_n(x) :≡ ∃u (u = bin(n) ∧ ∃Y (Sharp(Y) ∧ A(Y, x, u))).
```

`Sharp` is `Π¹₂` and `A` is arithmetic. The leading number quantifier
preserves liberal `Σ¹₃`, and the budget numeral occurs once, giving size
`C + |bin(n)| ≤ C + 6·log₂(n+2)`. In `W`, the only `Y` with `Sharp(Y)`
is `0#`, so `χ_n` names `N_{Z₂}^L(n) + 1`. ∎ **[paper; the ingredients
are the background facts above]**

In `L` itself, `χ_n` names nothing, because no set of numbers satisfies
`Sharp`.

**The general pattern.** Let `M ⊆ W` be universes, and suppose `W` has a
set of numbers `r` that computes `Th²(M)` and is a `Π¹_j` singleton in `W`.
Then `N_{j+1}^W(C + 6·log₂(n+2)) > N_{Z₂}^M(n)`. The proof is the same.
For `M = L` and a Cohen extension, `Th²(L)` is present but undefinable
(§1), so the pattern does not apply. For `0#`, `j = 2`. **[paper]**

## 2a. Jensen's real: definable and generic

Added 2026-11-28. §1 and §2 leave open which property of `0#` does the
work: its short definition, or the fact that it codes the truth of `L`.
Jensen's real separates the two. It is generic over `L`, like a Cohen
real, and it has a `Π¹₂` definition, like `0#`. The answer here is
partial: one direction is clean, and the other runs into a specific
obstacle.

**Background.**

- Jensen's forcing `J = ⋃_{α<ω₁} J_α` is defined in `L` by a construction
  of length `ω₁`, and each `J_α` is a countable set of perfect trees. Over
  `L` it adds a single `J`-generic real `a`, and "being a `J`-generic
  real" is a `Π¹₂` property. So `{a}` is a `Π¹₂` singleton in `L[a]`, and
  `a ∉ L`. **[checked as restated by Kanovei–Lyubetsky, arXiv 1702.03566,
  §1; Jensen's original paper, "Definable sets of minimal degree" (1970),
  not read]**
- `J` satisfies the countable chain condition in `L`, and like Sacks
  forcing it is `ω^ω`-bounding: every function from ℕ to ℕ in `L[a]` is
  dominated by one in `L`. **[classical, from memory]**
- `L[a]` satisfies GCH, so CH. **[classical]**

**The clean direction: every `W ⊇ L` names at least as well as `L`.** The
proof of Theorem 1.3 used only two facts: `Constr` is `Σ¹₂`, and Shoenfield
absoluteness holds between `L` and the larger universe. Both hold for
every universe `W ⊇ L`. So for every `k ≥ 3`,

```
N_k^L(n) ≤ N_k^W(C·n + C)      for every W ⊇ L,
```

including `W = L[a]` and `W = L[0#]`. **[paper, same sketch as Theorem 1.3]**

**The other direction, and where it breaks.** For the Cohen real,
Theorem 1.2 turned each `L[c]`-naming formula into an `L`-naming formula
through the forcing relation. That step used weak homogeneity: the empty
condition decides every sentence. Jensen's forcing is not weakly
homogeneous, and cannot be. If it were, no sentence could single out the
generic real, yet `a` has a `Π¹₂` definition. So the number a formula
names in `L[a]` depends on which conditions lie in the generic filter,
and that filter is not in `L`.

Two natural repairs fail.

1. *Take the maximum over all conditions.* `L` can define, for each `φ`,
   the set of numbers that some condition forces `φ` to name. But that set
   can be infinite. For example, `φ(x) :≡ "x is the least element of the
   unique `J`-generic real"` is `Σ¹₃`, has size independent of the value,
   and different conditions force it to name different numbers. So the
   maximum need not exist.
2. *Use `ω^ω`-bounding.* `n ↦ N_k^{L[a]}(n)` is a function in `L[a]`,
   since it is computable from `Σ¹_k` truth in `L[a]`. So some `f ∈ L`
   dominates it. But `f` is an arbitrary constructible function, and
   nothing makes it nameable in `L`'s second-order arithmetic by a short
   formula. Constructible reals need not be second-order definable
   without parameters.

What survives is a bound *with a parameter*: if `p` is a condition in the
generic filter that decides the relevant formulas, then `L[a]`'s naming
up to size `n` is bounded by `L`'s naming with `p` as an extra constant.
This is a bound on naming relative to a real, not on parameter-free
naming. **[paper, sketch]**

**The question in sharp form [open].** Does `N_3^{L[a]}` beat `N_k^L` for
large `k`, or even for all `k`, as `N_3^{L[0#]}` does? A yes needs the
generic `a` to encode, at positions that `L[a]` can name cheaply, numbers
larger than `L`'s records. A no needs a way to remove the parameter
above, for example a fusion argument showing that the conditions
deciding a formula of size `n` can be taken from a set `L` can name in
about `log n` symbols.

**Where this leaves the comparison.**

| new set of numbers over `L` | short definition? | codes truth of `L`? | effect on second-order records |
|---|---|---|---|
| Cohen real `c` | no | no | none, up to linear rescaling (Theorem 1) |
| Jensen's real `a` | yes, `Π¹₂` | no (generic) | at least `L`'s; at most one level more (§2d) |
| `0#` | yes, `Π¹₂` | yes | one level beats all of `L` (Theorem 2) |

So the clean contrast is between the first and third rows. Jensen's real
shows that "has a short definition" and "carries no information" can be
combined. It also shows that the homogeneity used in Theorem 1 is
essential to that argument, not a convenience.

## 2b. Jensen's real, second pass: the question is about the forcing

Added 2026-11-28, later the same day. §2a left the upper bound open
because a parameter could not be removed. This section shows why it
can't be removed in general, and turns the question into a concrete
property of Jensen's forcing `J`. Notation: for an infinite 0/1 sequence
`x`, `e_n(x)` is the position of its `(n+1)`-th 1. A perfect tree `T` is
*`h`-sparse from `m`* if every branch `x` of `T` has `e_n(x) > h(n)` for
all `n ≥ m`. The branches of such a tree have their 1s spread out at
least as fast as `h` grows.

**Standing assumption.** `J` contains the full tree and is closed under
restriction: if `u ∈ T ∈ J`, then the cone `T↾u` (the nodes of `T`
compatible with `u`) is in `J`. This is part of the standard definition
of a perfect-tree forcing. **[checked: Kanovei–Lyubetsky, arXiv
1408.3901, §2, as a definition; that Jensen's `J` satisfies it is
expected, not checked]** `Gen_J(Y)` is the `Π¹₂` formula "`Y` is
`J`-generic over `L`" (§2a background).

**Proposition 4 (the empty condition decides almost nothing).** Let
`λ(x) :≡ ∃Y (Gen_J(Y) ∧ x = min Y)`, a `Σ¹₃` formula of fixed size. For
every number `m` there is a `J`-generic `a` over `L` such that `λ` names `m`
in `L[a]`.

*Proof.* The cone of the full tree at the node `0^m 1` is a condition
that forces "the least element of the generic real is `m`". ∎ **[paper]**

So, unlike a Cohen real, the *naming relation* of a Jensen extension
varies with the generic, already at a fixed formula of fixed size. This
is why no bound of the form "maximum over all conditions" can work: here
the maximum is infinite. An *eventual* bound forced by the empty condition
does work. That is the route of the general theorem in §2d.

**Proposition 5 (sparseness of the generic is decided by one condition).**
Let `h` be a function in `L` and `m` a number. A `J`-generic `a` is
`h`-sparse from `m` (that is, `e_n(a) > h(n)` for all `n ≥ m`) iff the
generic filter contains a condition that is `h`-sparse from `m`.

*Proof.* The set `S` of sequences that are `h`-sparse from `m` is closed:
"`e_n(x) > h(n)`" says `x` has at most `n` ones among its first
`h(n) + 1` places, which depends on a finite initial segment. Let `D` be
the set of conditions `T` with either `[T] ⊆ S` or `[T] ∩ S = ∅`. `D` is
dense. If `[T] ⊄ S`, some node `u` of `T` has a cone disjoint from the
closed set `S`, and `T↾u ∈ J` by the standing assumption. The generic
meets `D`. If `a ∈ S`, the condition it meets cannot be disjoint from
`S`, so it is `h`-sparse from `m`. The converse is immediate. ∎ **[paper]**

**Corollary 6 (a clean dichotomy for the `e_n` names).** Let
`h = N_{Z₂}^L`, a function in `L`.

- If some condition `T ∈ J` is `h`-sparse from some `m`, then forcing
  below `T` gives a Jensen real `a` with

  ```
  N_3^{L[a]}( C + 6·log₂(n+2) ) > N_{Z₂}^L(n)      for all n ≥ m,
  ```

  witnessed by "`x = e_n` of the unique `J`-generic real". Such a Jensen
  real beats all of `L`'s second-order naming, exactly as `0#` does
  (Theorem 2), though it carries no truth about `L`.
- If no condition in `J` is `h`-sparse from any `m`, then no Jensen real
  beats `L` eventually in this way.

Which case holds is a property of `J` alone, so it is a question about
`L`. **[paper, from Proposition 5]**

**Proposition 7 (a definable sparse condition gains nothing).** If
`T ∈ J` is defined in `L` by a parameter-free `Σ¹_j` formula, then `L`
already names `g_T(n) := min_{x ∈ [T]} e_n(x)` with a `Σ¹_{j+1}` formula
of size `C + 6·log₂(n+2)`. The minimum is arithmetic in `T`: it is the
least position of an `(n+1)`-th 1 along any node of `T`, since `T` has no
dead ends. So encoding growth in a condition that `L` can define buys at
most a shift of about one level. For the first case of Corollary 6 to
beat `L` outright, the sparse condition must be one that `L` cannot
define at low level. **[paper]**

**Jensen's own forcing.** See §2c. An earlier version of this paragraph
guessed that every tree in `J` contains the branch `s⌢111…` above each
node `s`. That guess was wrong-headed: generic refinement removes every
real of the countable model it is generic over, `s⌢111…` included. §2c
uses that same feature to settle the `e_n` case.

**Where the question now stands.**

1. *Settled:* every universe containing `L` names at least as well as `L`
   at each level `k ≥ 3` (§2a).
2. *Settled:* in a Jensen extension the naming relation of a fixed formula
   depends on the generic (Proposition 4). So "the" records of "the"
   Jensen extension are really a family indexed by the generic.
3. *Settled, given two expected facts about Jensen's construction (§2c):*
   no Jensen real beats `L` through the `e_n` names. They gain at most a
   bounded number of levels, and `J` has no condition that is sparse
   beyond `N_{Z₂}^L` (the second case of Corollary 6).
4. *Now settled up to one level (§2d):* other ways of reading numbers
   off `a`. The original note follows. Proposition 5 works for
   any property of `a` that is a closed condition. A general extraction
   "`F(a)(n) > h(n)`", with `F` computable, is open instead, and then the
   generic need not be decided by one condition. Ruling out every
   extraction would need a *definable Sacks property* for `J`: every
   function on ℕ that `L[a]` defines at level `k` is dominated by one that
   `L` names at level `k + c`. That would give the bounded level shift of
   §2a without any parameter. I know no source stating it.

So the short answer to "does a short definition alone move the records?"
is "by at most one level" (§2d). Whether it moves them at all, at the
same level, is still open.

## 2c. Settling the `e_n` names

§2d gives the eventual no-out-naming conclusion for these names without
(J1) or (J2). Proposition 8 gives a separate explicit bound at every
input for a specified tree under those hypotheses.

Added 2026-11-28. Two facts about Jensen's construction are assumed. I
expect both from how the construction works, but have not checked them
against Jensen's or Devlin's text.

- **(J1)** Some stage `J_{α₀}` with `α₀ ≥ 1` is predense in `J`: every
  condition is compatible with one of its trees. The sequence
  `⟨T_i : i ∈ ℕ⟩` listing that stage is definable in `L`'s second-order
  arithmetic without parameters, by a `Σ¹_j` formula. *Why expected:*
  each stage is a countable set that must stay predense
  (Kanovei–Lyubetsky, arXiv 1702.03566, §3, **[checked]**). The first
  stages are produced by a definable recursion (`<_L`-least choices over
  countable levels of `L`).
- **(J2)** No tree in `J_{α₀}` has an eventually-zero branch. *Why
  expected:* a refinement stage is generic over a countable `L_β`, which
  contains every eventually-zero sequence. A generic perfect subtree
  avoids any given real of the model it is generic over, by an easy
  density argument.

**Lemma.** Let `T` be a perfect tree with no eventually-zero branch. For
each length `p` let `R_T(p)` be the longest run of zeros that can follow
a node of `T` of length `p`. This is finite: there are finitely many such
nodes, and if `u⌢0^k ∈ T` for every `k` then `u⌢0^ω` would be a branch,
by König's lemma. Put `B_T(p) := max_{q ≤ p} (q + 1 + R_T(q + 1))` and
`b_T(n) := B_T^{(n)}(R_T(0))`, the `n`-fold iterate. Then every branch
`x` of `T` has `e_n(x) ≤ b_T(n)` for all `n`, and `b_T` is arithmetic in
`T`. *Proof.* The first 1 of `x` comes within `R_T(0)` places of the
start. After the `n`-th one, at position `e_n(x)`, the next 1 comes within
`1 + R_T(e_n(x) + 1)` places. Induct. ∎ **[paper]**

**Proposition 8.** Assume (J1) and (J2). For every Jensen generic `a`
there is `i` such that

```
e_n(a) ≤ b_{T_i}(n) ≤ N_{j+1}^L( C + 6·log₂(i+2) + 6·log₂(n+2) )      for all n.
```

So reading positions of 1s off a Jensen real names nothing that `L`
cannot name one level higher with logarithmically longer formulas. In
particular no condition of `J` is sparse beyond `N_{Z₂}^L`, and the
second case of Corollary 6 holds.

*Proof.* By (J1) the generic filter contains some `T_i`, so `a ∈ [T_i]`,
and the Lemma gives the first inequality. "`x = b_{T_i}(n)`" is
arithmetic in `T_i`. Putting the `Σ¹_j` definition of the list in front,
with the numerals `bin(i)` and `bin(n)`, gives a `Σ¹_{j+1}` formula of
the stated size that names `b_{T_i}(n)`. For the last claim: suppose
`T ∈ J` were `h`-sparse from `m`, with `h = N_{Z₂}^L`. By (J1) some
`T'' ⊆ T` lies below some `T_i`. Its branches would then satisfy
`h(n) < e_n ≤ b_{T_i}(n)` for all `n ≥ m`. But `b_{T_i}(n)` is at most
`N_{j+1}^L` of a logarithmic argument, which `N_{Z₂}^L(n)` eventually
exceeds. Contradiction. ∎ **[paper, conditional on (J1), (J2)]**

**What this does and does not settle.**

- It settles the one family of names that §2b could reduce to a single
  condition: Jensen's real does not out-name `L` through where its 1s
  are. The reason fits the rest of this note. The only way the generic
  could carry fast growth is through a condition, and the conditions it
  must pass through early on are ones `L` can describe.
- Prop. 4 still stands. A fixed formula like "the least element of `a`"
  can name any number, for a suitable generic. Over a single size that
  is unbounded, but over the growth of the record function it gains
  nothing, by Proposition 8, since the least element is `e_0(a) ≤
  b_{T_i}(0)`, a constant for each generic.
- Other extractions were open here; §2d settles them up to one level. The
  original remark follows. A number read off `a` by an arbitrary
  computable functional `F` is bounded on `[T]` only for conditions `T`
  on which `F` is total, and the early, describable trees `T_i` need not
  be among them. Closing that gap is the "definable Sacks property" of
  §2b, item 4. A natural route is to show that for each `F`, the conditions
  making `F` total on all of `[T]` and lying inside a describable early
  tree are predense. I have not done this.

## 2d. The general one-level bound (PR #50)

Added 2026-11-28 to reconcile with `JENSEN-NAMING-UPPER-BOUND.md` (merged PR #50, **[paper]**). Its theorem: for each `k ≥ 1` there is `C_k` such that
for every Jensen generic `a`,

```
N_k^{L[a]}(n) < N_{k+1}^L( C_k + 6·log₂(n+2) )      eventually in n.
```

The step that removes the parameter, which §2a and §2b could not, is this.
Jensen's forcing is ccc and `ω^ω`-bounding. So take a maximal antichain
`{p_i}` with `p_i` forcing "`N_k^{L[ȧ]} ≤* g_i`" for constructible `g_i`.
Then `g(n) := max_{i ≤ n} g_i(n)` is a single constructible function that
the empty condition forces to be an eventual bound. The `<_L`-least such
`g` is definable in `L`'s second-order arithmetic one level up, by the
definability of forcing over `HC^L` for this construction. This bounds
the growth of the record function without bounding any single value,
which matches Proposition 4.

Relation to this note:

- The constant `C_k` is independent of the generic. The eventual cutoff
  may depend on it. For the `e_n` name, apply the theorem at level 3 to its
  budget `b(n) = C′ + 6·log₂(n+2)`, rounded up for an integer input. The
  resulting level-4 budget `C_3 + 6·log₂(b(n)+2)` is at most `n` for all
  sufficiently large `n`. Thus `e_n(a) ≤ N_{Z₂}^L(n)` eventually, ruling
  out the first case of Corollary 6 without (J1) or (J2). Proposition 8
  retains its explicit all-input, tree-indexed estimate at level `j+1`
  under those hypotheses.
- Together with the lower bound of §2a, Jensen's real sits between `L`'s
  level `k` and level `k + 1` at every `k ≥ 3`, in contrast with `0#`'s
  jump past all levels (Theorem 2).
- Open, as PR #50 also says: the same-level comparison
  `N_k^{L[a]}(n) ≤ N_k^L(Cn + C)`.

I have read the statement and the proof outline in that file but have not
re-checked its lemmas (forcing over `HC^L`, name reduction, the stage
certificates).

## 3. How this sits with the rest

- **Prop A of the CH survey says CH can't move a second-order record.**
  Here both pairs satisfy CH, and one pair's records differ by every
  second-order rung at once. So second-order records are
  universe-dependent, and the cause can be identified: a definable real
  that codes the old universe's truth.
- **Large cardinals and records.** Belief in `0#` (which follows from a
  measurable) does not move a rung for the universe you are in. But it
  places the whole second-order naming hierarchy of `L` below one rung of
  the real universe. This is the cross-universe form of
  `LARGE-CARDINALS-AND-THE-LADDER.md`'s claim that large cardinals fix
  second-order truth: in the real universe `L` is a small, fully
  described model, as `V_κ` is for an inaccessible `κ` in
  `SECOND-ORDER-RAYO.md`. **[opinion: the analogy]**
- **Woodin cardinals freeze records only among forcing extensions.**
  `CH-AND-NAMING.md` Proposition 7 says second-order records are the same
  in every set-forcing extension when there is a proper class of Woodin
  cardinals. Theorem 2 compares universes not related by forcing, which
  that result does not cover. Theorem 1 gives a weaker version (up to
  linear rescaling) for Cohen forcing over `L`, with no large cardinals at
  all.

## 4. Open items

1. Theorem 1 Part 3 for a general ground `V`. This needs a ground whose
   sets of numbers are projectively definable in `V[c]`; for many `V` they
   are not.
2. Strict *inequality* of records, not just growth, between `L` and
   `L[c]` at a fixed size: is `N_3^L(n) ≠ N_3^{L[c]}(n)` for some `n`? Each
   side bounds the other only after rescaling, so exact equality is open.
3. Universes with the same sets of numbers have identical second-order
   records, trivially. Is there a pair with different sets of numbers,
   neither containing a definable set coding the other's second-order
   truth, whose second-order records differ in growth?
4. Jensen's real: the same-level comparison
   `N_k^{L[a]}(n) ≤ N_k^L(Cn + C)` (§2d; PR #50 leaves it open too).
5. Count the symbols in `χ_n` (dominated by `Sharp`) and in `ρ` from the CH
   survey. Both need an explicit `Σ¹₂`/`Π¹₂` coding of countable models,
   which `ch-naming/ch_formula.py` does not yet have.
