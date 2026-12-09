# Numerosity: part–whole size on the ladder, and what CH becomes

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](README.md).

Written 2026-11-29. The question: is Cantor's cardinality even the right measure of size?
There are at least four rival notions of size: measure, Baire category,
numerosity (Benci–Di Nasso, which keeps Euclid's "the whole is greater
than the part") and definability/naming. This note takes the third one
and asks two things.

1. **Price it.** Where does numerosity sit on the project's cost scales
   (`ASSUMPTION-COST-SCALE.md`)? What does it cost in consistency
   strength, in choice and in definability, and what naming power does it
   add?
2. **CH under part–whole size.** Does CH, or something like it, have a
   meaningful form? Is the numerosity of `ℝ`, or of a set of reals,
   determined or independent?

Builds on `CH-AS-COMPRESSION.md` (PR #54: compression lives in `L` and
dies under PD), `FREILING-DARTS-AS-NAMING.md` (PR #52: nameable anti-dart
functions), `CH-PRICE-BOTH-SIDES.md` (PR #53), `CH-AND-NAMING.md` and
`FINITE-SHADOWS-OF-CH.md` (PR #55). Status of each item:
`NUMEROSITY-CHECKLIST.md`. The counting step of
each proof is checked by `numerosity/finite_checks.py` **[script]**.

Tags as elsewhere: **[classical]** standard, cited from memory unless a
source is named; **[source]** checked against the paper this session;
**[paper]** argued here and not independently checked; **[script]**;
**[expected]**; **[open]**.

## 0. In plain language

- **What numerosity is.** Count a set of naturals `A` by its counting
  function `c_A(n) = |A ∩ [1, n]|`, and let an ultrafilter `U` decide the
  "limit" of that sequence. The result `num_U(A)` is a nonstandard natural
  number. A proper subset always gets a strictly smaller number. For sets
  of reals one counts `A ∩ F` for finite sets `F` instead (§1).
- **Consistency price: zero.** ZFC proves numerosities exist. So on the
  consistency-strength scale numerosity is horizontal, like CH.
- **Choice price: real, and sharp.** Over ZF numerosity is a choice
  principle. Every numerosity on the subsets of `ℕ` yields a set of reals
  without the Baire property (Theorem 1). So ZF + DC cannot prove one exists
  (Shelah's model), and one nonprincipal ultrafilter on `ℕ` is enough. The
  exact price between those two is open (Q1).
- **Definability price: numerosity is never nameable in a regular
  universe.** Under PD no numerosity on `P(ℕ)` is projective. In `L` there
  is one with a `Δ¹₂` name. So far this matches the compression note. The
  match breaks at level 2. A `Δ¹₂`-nameable numerosity exists in the Sacks
  model, where no real constructs all reals. It does not exist after adding
  `ℵ₁` Cohen reals to `L`, where CH still holds, or in the random-real
  model. So "nameable part–whole
  size" is independent of CH in both directions (Theorem 3, the table in §2.4).
- **Naming power: none or unlimited, depending on what you allow.** The
  part every numerosity agrees on is eventual domination of counting
  functions. That is arithmetic and adds nothing (Proposition 4). A single
  numerosity, used as a primitive, can encode *any* real you like
  (Proposition 5). So a naming language with a primitive "`num(X) <
  num(Y)`" has no fixed record function until you say which numerosity you
  mean. Numerosity is a free parameter on the ladder, not a rung.
- **The literal CH analogue is trivially false.** Under part–whole size,
  `ℕ ⊊ ℕ ∪ {π} ⊊ ℝ` gives sizes strictly between `num(ℕ)` and `num(ℝ)` in
  every universe. "No intermediate size" has no content.
- **The numerosity of `ℝ` is not determined, but not in CH's way.** CH is
  independent *between universes*. Numerosity is underdetermined *inside
  one universe*, by the choice of ultrafilter. Inside one universe,
  part–whole size doesn't even decide whether the rationals are fewer
  than the irrationals (Proposition 6). What every numerosity agrees on is
  finite bookkeeping, and it is the same in every universe. So the
  determined core of numerosity contains no CH-like independence at all.
- **CH comes back as soon as numerosity is tied to length or to Cantor
  size.** Three results:
  - (Theorem 8) Ask that the *proportion* `num(X)/num([0,1])` be countably
    additive and extend length. Such a numerosity exists iff Lebesgue
    measure has a countably additive extension to all sets. That refutes
    CH (the continuum is then at least weakly inaccessible), and it costs
    exactly a measurable cardinal.
  - (Proposition 9) "Every set of fewer than continuum many reals has
    proportion 0 in every numerosity that extends length" is equivalent to
    `non(N) = 2^ℵ₀`. CH implies it, and so does MA. It fails in the random
    real model. This is the honest CH analogue. The part–whole and Cantor
    notions of "small" agree under CH and come apart without it.
  - (Theorem 10, Freiling's darts) For every numerosity with the product
    rule and every linear order of the reals, the set of pairs `(x, y)`
    with `y` before `x` has proportion exactly ½. The symmetry intuition
    behind Freiling's darts is a theorem of part–whole counting. What CH
    adds is that the sections are negligible (countable vertically,
    co-countable horizontally), so the iterated proportions are 0 and 1.
    Without CH (in Friedman's random-real model) no set has negligible
    sections that way. So the darts argument fails at Fubini, not at
    symmetry, and numerosity puts a number (½) on the gap.
- **How rare decided comparisons are (§3.5–3.6, added in a second pass).** Counting window by window decides a comparison only when
  one set eventually stays ahead. For a random set against its complement
  that fails with probability 1, and no choice of checkpoints fixes it
  (Props 12, 13). The best convention gets densities and residue classes
  exactly right (evens = odds, primes < evens). It cannot make shifts
  size-preserving, and everything else it decides is a convention
  (Prop 14).
- **Follow-up (§5b, sources checked).** The Cohen and random rows are
  confirmed, and they extend to every numerosity definable from ordinals
  and reals (Schilhan). New: the `ω₂` Laver model has no nameable
  numerosity (Theorem 18), so Conjecture 11 passes the Laver test. A
  nameable numerosity forces `𝔟 = cov(M) = cov(N) = ℵ₁` (Cor 19).
  Correction: the richer numerosity theories in the literature
  (asymptotic, selective) are *not* free. Their existence is independent
  of ZFC: CH gives them, and Shelah's no-P-point model refutes them
  (Prop 20).
- **Next attacks (§5).** (a) Show the exact choice price (Q1): does a
  numerosity on `P(ℕ)` give a nonprincipal ultrafilter in ZF? (b)
  Characterise `Δ¹₂` numerosities (Conjecture 11): one exists iff some
  ultrafilter of some `L[b]` generates an ultrafilter in `V`. (c) Price
  "invariant numerosity naming" as quantification over ultrafilters. That
  is the `Π²₁` level, which is exactly where `CH-PRICE-BOTH-SIDES.md` puts
  the routes to ¬CH.

## 1. Set-up

**Numerosity on `P(ℕ)`.** A *numerosity* is a map `num` from `P(ℕ)` to the
non-negative part of an ordered commutative ring `R` with

- `num({k}) = 1` for every `k`, and
- `num(A ∪ B) = num(A) + num(B)` for disjoint `A, B`.

Part–whole follows: if `A ⊊ B` then `num(B) = num(A) + num(B \ A) >
num(A)`. Benci–Di Nasso call this an *elementary numerosity*. They also
study labelled sets and the product rule. Benci–Bottazzi–Di Nasso,
"Elementary numerosity and measures" (arXiv 1212.6201), Definition 2.1,
use exactly these two axioms with values in a non-Archimedean field
**[source]**. Their Prop. 2.2 notes that with real values only finite sets
can carry one, so the ring must be non-Archimedean.

**The standard example.** Let `U` be a nonprincipal ultrafilter on `ℕ` and
put `num_U(A) = [n ↦ c_A(n)]_U ∈ ℕ^ℕ/U`. Additivity is pointwise. Singletons
give the class of a sequence that is eventually 1. **[classical]**

**Point sets.** For a set `Ω` (e.g. `ℝ`), let `Fin(Ω)` be its finite
subsets. An ultrafilter `U` on `Fin(Ω)` is *fine* if it contains
`{F : x ∈ F}` for every `x`. Then `n_U(X) = [F ↦ |X ∩ F|]_U` is a
numerosity on `P(Ω)`. This is the construction in BBDN's proof of their
Theorem 3.1 **[source]**. The *square numerosity* on `P(Ω²)` is
`n²_U(Z) = [F ↦ |Z ∩ F²|]_U`. It is again a numerosity, since each pair
`(x, y)` lies in `F²` for `U`-most `F`. It satisfies the product rule
`n²_U(X × Y) = n_U(X) · n_U(Y)`.

**Proportion.** Every ordered commutative ring is a domain and embeds in
its ordered fraction field. For `num(Ω) > 0` put
`μ_num(X) = st(num(X)/num(Ω))`, where `st(x) = sup{q ∈ ℚ : q ≤ x}` for
bounded `x`. Then `st` is additive on bounded elements, so `μ_num` is a
finitely additive probability on `P(Ω)`. For infinite `Ω`, `num(Ω) > k`
for every `k`, so finite sets get `μ_num = 0` (diffuse). This needs only
ZF. **[paper, routine]**

The literature goes further, in directions this note doesn't need: Euclidean
numerosities, which also respect a Cantor-style "A is smaller iff A is
equinumerous to a proper subset of B" (Forti, arXiv 2212.05527, Def. 1.1,
**[source]**), and numerosities of point sets over `ℝ` (Di Nasso–Forti,
Trans. AMS 362 (2010)). The abstract of the latter says a key ordering
property for countable sets holds "under mild set-theoretic hypotheses (e.g.
`cov(B) = c < ℵ_ω`)" **[source, abstract only]**. So a cardinal
characteristic of the continuum already appears in the existence theory
of nice numerosities. §3 shows why that is natural. Philosophical
background: Mancosu, "Measuring the size of infinite collections of
natural numbers" (RSL 2009), and Parker, "Set size and the part–whole
principle" (RSL 2013), who argues that part–whole sizes are arbitrary.
Propositions 4–6 below are precise versions of Parker's point
**[classical, from memory]**.

## 2. Pricing numerosity

### 2.1 Consistency strength: zero

ZFC proves a nonprincipal ultrafilter on `ℕ` exists, hence a numerosity.
Over ZF the statement "a numerosity on `P(ℕ)` exists" is consistent
whenever ZF is (it holds in `L`). Its negation is consistent too (§2.2).
Neither side costs any consistency strength, so on the consistency scale
numerosity is horizontal, like CH (`CONTINUUM-HYPOTHESIS-NOTES.md`).

### 2.2 Choice: numerosity forces a non-Baire set

**Theorem 1 (ZF).** Let `μ` be a diffuse finitely additive probability on
`P(ℕ)`. Then the map `A ↦ μ(A)` on Cantor space `2^ℕ` is not Baire
measurable. In particular, if `num` is a numerosity on `P(ℕ)`, then some
set `{A : μ_num(A) > q}` lacks the Baire property. **[paper; the
conclusion is classical folklore in the Sierpiński–Talagrand line]**

*Proof.* Suppose `f(A) = μ(A)` is Baire measurable. `f` is invariant under
finite changes of `A`, because finite sets have measure 0. Each set
`{A : f(A) > q}` therefore has the Baire property and is a tail set, so
by the topological 0–1 law it is meagre or comeagre. Hence `f = c` on a
comeagre set `G`, for some constant `c`. The maps `(A, B) ↦ A ∩ B` and
`(A, B) ↦ A \ B` from `2^ℕ × 2^ℕ` onto `2^ℕ` are continuous and open, so
preimages of comeagre sets are comeagre. So there are `A, B` with
`A, A ∩ B, A \ B ∈ G`. Then `c = μ(A) = μ(A ∩ B) + μ(A \ B) = 2c`, so
`c = 0`. Complementation is a homeomorphism, so some `A` has `A, ℕ \ A ∈ G`,
and then `1 = μ(A) + μ(ℕ \ A) = 2c = 0`. That is a contradiction. ∎

**Corollary 2.** ZF + DC + "every set of reals has the Baire property"
proves there is no numerosity on `P(ℕ)`. That theory is equiconsistent
with ZF (Shelah 1984; unlike measurability, the Baire property needs no
inaccessible) **[classical]**. So ZF + DC does not prove that a
numerosity exists.

**Upper bound.** One nonprincipal ultrafilter on `ℕ` gives `num_U`. That is
far weaker than the Boolean prime ideal theorem.

**Q1 [open].** In ZF, does the existence of a numerosity on `P(ℕ)` imply a
nonprincipal ultrafilter on `ℕ`? Theorem 1 only extracts a diffuse
finitely additive measure. I don't know whether "diffuse finitely
additive probability on `P(ℕ)`" is strictly weaker than "nonprincipal
ultrafilter" over ZF (Pincus–Solovay 1977 is the place to look). The
obvious attempt to build a numerosity from a measure, by putting
`num(A) = μ(A)·H + (finite correction)`, needs an additive correction term
that extends counting on finite sets. That is a numerosity again, one
level down, so the attempt is circular.

### 2.3 Definability: what a name for a numerosity costs

For an ultrafilter numerosity, the comparison relation and the ultrafilter
are inter-reducible:

- `num_U(A) ≤ num_U(B)` iff `{n : c_A(n) ≤ c_B(n)} ∈ U`, which is a
  continuous reduction to `U`.
- Conversely `D ∈ U` iff `num_U(X_D) > num_U(Y_D)` for the computable
  pair `X_D, Y_D` of Proposition 5 below.

So "`num_U` has a name of complexity `Γ`" means the same as "`U` is a
`Γ`-set of reals", for any pointclass `Γ` closed under continuous
preimages.

**Theorem 3.** **[paper from classical ingredients]**

1. *(Large cardinals.)* Under PD no numerosity on `P(ℕ)` has a projective
   proportion map. Under `AD^{L(ℝ)}` (e.g. ω Woodins with a measurable
   above) no numerosity on `P(ℕ)` lies in `L(ℝ)`. Reason: every set of
   reals there has the Baire property, so Theorem 1 applies.
2. *(`L`.)* If `V = L` there is a nonprincipal ultrafilter on `ℕ`, even a
   P-point, that is `Δ¹₂`. Build it along the `Σ¹₂` good well-order `<_L`
   of the reals by the greedy recursion: put the `α`-th real in, or put
   its complement in, preserving the finite intersection property and
   P-point-ness. Each decision depends on a countable initial segment, so
   "`A ∈ U`" says that some countable `L_α` computes the recursion up to
   `A` and puts `A` in. That is `Σ¹₂`, and its complement is `Σ¹₂` the same
   way. So `L` has a `Δ¹₂`-nameable numerosity. **[classical]**
3. *(Sacks model.)* Let `W_S` be the `ω₁`- or `ω₂`-length countable-support
   Sacks iteration over `L`. Sacks forcing preserves P-points
   (Baumgartner–Laver 1979). Preservation of P-points survives
   countable-support iteration of proper forcings (Shelah, *Proper and
   Improper Forcing* VI; Blass–Shelah) **[classical, from memory]**. So the
   `L`-P-point `U_L` of part 2 generates an ultrafilter `U'` in `W_S`.
   Since `A ∈ U'` iff `∃B (B ∈ U_L ∧ B ⊆* A)`, and "`B ∈ U_L`" is `Σ¹₂`,
   the ultrafilter `U'` is `Σ¹₂` and hence `Δ¹₂`. In `W_S` no real
   constructs all reals (`CH-AS-COMPRESSION.md` §7c). CH holds in the
   `ω₁` version and fails in the `ω₂` version.
4. *(Cohen models.)* Add `ℵ₁` (or `ℵ₂`) Cohen reals to `L`. Every real `a`
   lies in an extension by countably many of them, and the rest are Cohen
   over `L[a]`. By Judah–Shelah, "every `Δ¹₂` set has the Baire property"
   is equivalent to "for every real `a` there is a Cohen real over `L[a]`"
   **[classical]**. So every boldface `Δ¹₂` set has the Baire property, and
   no numerosity is `Δ¹₂`, even with a real parameter. CH holds in the
   `ℵ₁` version.
5. *(Random models.)* Add `ℵ₁` or `ℵ₂` random reals to `L` (measure
   algebra). Every real `a` has random reals over `L[a]`. By the measure
   version of Judah–Shelah, every `Δ¹₂` set is then Lebesgue measurable
   **[classical]**. A nonprincipal ultrafilter is never measurable
   (Sierpiński), so again no numerosity is `Δ¹₂`. This model has no
   Cohen reals, so part 4's argument does not apply. Measure does the
   work instead of category.

### 2.4 The table, and how it differs from compression and Freiling

| universe | CH | `Δ¹₂` (boldface) numerosity | compression `Comp` (PR #54) | `Σ¹₂(a)` anti-dart function (PR #52) |
|---|---|---|---|---|
| `L` | yes | yes (lightface) | yes, level 1 | yes |
| `L[c]`, one Cohen real | yes | yes, with parameter `c` (since `ℝ ⊆ L[c]`) | no | yes, parameter `c` |
| `L` + `ℵ₁` Cohen reals | yes | **no** | no | no |
| `L` + `ℵ₂` Cohen reals | no | no | no | no |
| `L` + `ℵ₂` random reals | no | no (by measure, Thm 3.5) | no | no |
| `ω₂` Laver iteration | no | no (Thm 18, §5b.3) | no | no |
| Sacks `ω₁` iteration `W_S` | yes | **yes** | no | no (no real constructs all reals) |
| Sacks `ω₂` iteration | no | **yes** | no | no |
| PD / ω Woodins | either | no (not even projective) | no | no |

**Reading.** For anti-dart functions at `Σ¹₂`, the dividing line is
"some real constructs all reals" (`FREILING-DARTS-AS-NAMING.md` §8a). For
nameable numerosity it is different. The question is whether a
*constructible-from-a-real ultrafilter survives* to `V`. The Sacks model
separates the two notions. So on the definability coordinate, numerosity
sits strictly lower than a nameable well-order of `ℝ`. You can name a
part–whole size without naming any well-order of the reals. And whether
you can do so is unrelated to CH (rows 3 and 6).

**Conjecture 11 (boldface level 2) [false, in print; corrected
2026-12-01].** *Schilhan, J. Symb. Logic 87 (2022) Thm 1.3, has a `Δ¹₂`
ultrafilter with `𝔲 = ℵ₂`, so no `L[b]`-ultrafilter generates it. See
[NAMEABLE-ULTRAFILTERS-SYNTHESIS.md](NAMEABLE-ULTRAFILTERS-SYNTHESIS.md).* A `Δ¹₂` nonprincipal
ultrafilter on `ℕ` exists iff for some real `b` some ultrafilter of
`L[b]` generates an ultrafilter in `V`. Theorem 3.3 is the "if" direction.
For "only if", the natural tool is Mansfield–Solovay: a `Σ¹₂(b)` set with a
member outside `L[b]` contains a perfect set. That alone doesn't bite,
since ultrafilters contain perfect sets. The test models to run next are
the Miller iteration (preserves P-points, adds unbounded reals) and the
Laver iteration (adds dominating reals and no Cohen reals). The random
model is settled by Theorem 3.5, and it fits the conjecture: a random real
splits every infinite ground set, so no ground ultrafilter survives.

### 2.5 Naming power

**Proposition 4 (the canonical core is arithmetic). [paper]** For
`A, B ⊆ ℕ`, `num_U(A) ≤ num_U(B)` for *every* nonprincipal `U` iff
`c_A(n) ≤ c_B(n)` for all but finitely many `n`. That relation is `Σ⁰₂`
in `(A, B)`.

*Proof.* If `E = {n : c_A(n) > c_B(n)}` is infinite, the Fréchet filter
plus `E` has the finite intersection property, so some nonprincipal `U`
contains `E`. ∎

Example: evens `E` and odds `O`. `c_O(n) - c_E(n)` is 1 at odd `n` and 0 at
even `n` **[script (2)]**. So `num_U(O) = num_U(E) + 1` if `U` contains
the odd numbers, and they are equal otherwise. Whether evens and odds
have the same size is a choice, not a fact.

**Proposition 5 (any real can be encoded). [paper; counting step: script
(1)]** For `D ⊆ ℕ` define `X_D, Y_D` greedily. Put `n` in `X_D` if
`1_D(n) - 1_D(n-1) = 1`, put `n` in `Y_D` if it is `-1`, and otherwise put
`n` in neither. Then `c_{X_D}(n) - c_{Y_D}(n) = 1_D(n)`, so
`num_U(X_D) > num_U(Y_D)` iff `D ∈ U`, and otherwise they are equal. Let
`D_k = {n : bit k of n is 1}`, an independent family. For any real
`r ⊆ ℕ` there is a nonprincipal `U` with `D_k ∈ U ⟺ k ∈ r`, so

  `k ∈ r  ⟺  num_U(X_{D_k}) > num_U(Y_{D_k})`,

with `k ↦ (X_{D_k}, Y_{D_k})` computable.

**Consequence for the ladder.** Add a primitive comparison "`num(X) ≤
num(Y)`" to any naming language, whether arithmetic, second-order or
Rayo's. The record function then depends on which numerosity is meant:

- Allow only statements true for *all* numerosities. At the level of
  single comparisons you get Proposition 4, which is arithmetic and adds
  no rung. With quantification over numerosities you are quantifying over
  ultrafilters, which are sets of reals. That is the `Σ²₁ / Π²₁` level,
  exactly where `CH-PRICE-BOTH-SIDES.md` puts CH and ¬CH (attack (c),
  §5).
- Allow one fixed numerosity. By Proposition 5 it can carry any real
  oracle `r`, for example `0^{(ω)}`, the truth set of second-order
  arithmetic, or any other real at all. The record function then
  dominates `BB^r`, with no upper bound across choices. In a PD universe
  no numerosity is projective (Theorem 3.1), so this oracle is never one
  you could have named.

So numerosity isn't a rung. It is a *free parameter* with zero consistency
cost, a non-trivial choice cost, and a definability cost that sits below
well-orders of `ℝ` and is unrelated to CH. **Cantor's cardinality is the
opposite.** On subsets of `ℕ` it is ZF-definable and canonical (`|A|` is
finite or `ℵ₀`), and its independence starts only at `P(ℝ)`.

## 3. CH under part–whole size

### 3.1 The literal analogue is empty

Part–whole gives `num(ℕ) < num(ℕ ∪ {x}) < num(ℝ)` for any irrational `x`,
in every universe and for every numerosity. "No size strictly between
`ℕ` and `ℝ`" is false for trivial reasons. Asking whether numerosity
*refines* cardinality (`|X| < |Y| ⇒ num(X) < num(Y)`) doesn't help either.
That makes CH a statement about how the numerosity values split into
cardinality classes, which is just CH again.

### 3.2 Is the numerosity of a set of reals determined?

**Proposition 6 (point sets). [paper]** Let `X, Y ⊆ Ω`. Then
`n_U(X) ≤ n_U(Y)` for every fine `U` on `Fin(Ω)` iff `X \ Y` is finite
and `|X \ Y| ≤ |Y \ X|`.

*Proof.* Let `E = {F : |X ∩ F| > |Y ∩ F|}`. If `E` meets every cone
`{F : F ⊇ F₀}`, then `E` and the cones have the finite intersection
property, so some fine `U` contains `E`. So the comparison is forced iff
some cone misses `E`, i.e. `|(X \ Y) ∩ F| ≤ |(Y \ X) ∩ F|` for all
`F ⊇ F₀`. Adding `k` points of an infinite `X \ Y` to `F₀` breaks this, so
`X \ Y` is finite. Then `F = F₀ ∪ (X \ Y)` needs
`|X \ Y| ≤ |(Y \ X) ∩ F₀|`, which can be arranged iff
`|X \ Y| ≤ |Y \ X|`, and then it holds for every `F ⊇ F₀`. ∎

In particular:

- For `X = ℚ` and `Y = ℝ \ ℚ` neither comparison is forced. There is a
  fine `U` with `n_U(ℚ) > n_U(ℝ \ ℚ)` (put many rationals into `F`), and
  one with the reverse.
- For infinite co-infinite `X`, the proportion `μ_{n_U}(X)` takes every
  value in `[0, 1]` as `U` varies.

So inside one universe part–whole size leaves almost everything about
sets of reals open, including how `ℚ` compares with the irrationals. The
comparisons that are forced are finite bookkeeping, and they are absolute
between universes. **The determined core of numerosity has no CH-like
independence.** CH-type statements can only enter when you quantify over
numerosities or put conditions on them. That is the next subsection.

The two kinds of indeterminacy are different. CH is *model indeterminacy*:
`ZFC` fixes the concept and the universe doesn't fix the answer. "Is `ℚ`
smaller than `ℝ \ ℚ`?" is *concept indeterminacy*: one universe and many
admissible sizes. Parker's critique is about the second kind. This note's
results say the second kind leaves no trace of the first until you tie
numerosity to measure.

### 3.3 Tying numerosity to length

**Theorem 7 (representation, ZFC). [paper; close to BBDN Thm 3.1, which
is stated for `μ` on a ring of sets **[source]**]** Let `μ` be a
non-atomic finitely additive probability on all of `P(Ω)`. Then there is a
fine ultrafilter `U` on `Fin(Ω)` with `μ_{n_U} = μ`, that is,
`st(n_U(X)/n_U(Ω)) = μ(X)` for every `X ⊆ Ω`.

*Proof.* Let `X₁, …, X_m` be sets, `ε > 0` and `F₀` finite. The atoms
`P_j` of the algebra generated by the `X_i` with `μ(P_j) = p_j > 0` are
infinite, since non-atomic measures vanish on finite sets. Let `F` be `F₀`
plus `⌊p_j N⌋` fresh points from each such `P_j`. For large `N`, every
`|X_i ∩ F|/|F|` is within `ε` of `μ(X_i)` **[script (4) checks the
bound]**. The sets
`G(X₁…X_m, ε, F₀) = {F ⊇ F₀ : ||X_i ∩ F|/|F| - μ(X_i)| < ε ∀i}` are
therefore nonempty. They are closed under finite intersection up to
refinement (merge the lists, take the minimum `ε` and the union of the
`F₀`). So they generate a filter. Extend it to an ultrafilter `U`. It
contains every cone, so it is fine, and `st` of the `U`-limit of
`|X ∩ F|/|F|` is `μ(X)`. ∎

Any finitely additive extension of Lebesgue measure on `[0, 1]` to all
sets is non-atomic: split into short intervals and use monotonicity. So
Theorem 7 applies to every such extension.

**Theorem 8 (σ-additive proportions refute CH). [paper from classical
ingredients]** The following are equivalent:

1. There is a numerosity on `P([0, 1])` whose proportion `μ_num` is
   countably additive and extends Lebesgue measure.
2. Lebesgue measure has a countably additive extension to all subsets of
   `[0, 1]`.

Both imply that there is a real-valued measurable cardinal
`κ ≤ 2^ℵ₀`, that `2^ℵ₀` is at least a weakly inaccessible cardinal, and hence ¬CH
and `2^ℵ₀ ≠ ℵ_n` for every `n` (Ulam 1930). The consistency strength of
(2) is exactly a measurable cardinal (Solovay 1971) **[classical]**.

*Proof.* (1)⇒(2): take `μ_num`. (2)⇒(1): Theorem 7. ∎

So "part–whole size whose proportions behave like a probability, with
countable additivity" sits on the large-cardinal part of the ladder
(`LARGE-CARDINALS-AND-THE-LADDER.md`, at the measurable) and decides CH
negatively. That is unusual: most CH-deciding packages cost little
(`AXIOMS-THAT-DECIDE-CH.md`), while this one costs a measurable because it
is a measure-theoretic statement in disguise.

**Proposition 9 (Cantor-small vs part–whole-negligible). [paper from
classical ingredients]** For `X ⊆ [0, 1]`, the values of `μ_num(X)` over
all numerosities whose proportion extends Lebesgue measure form exactly
the interval `[λ_*(X), λ^*(X)]` (inner to outer measure). This holds by
Theorem 7 together with Łoś–Marczewski (an extension can give `X` any value
in that interval) and Horn–Tarski (extend to all of `P`) **[classical]**.
Hence:

- `X`'s proportion is the same in all of them iff `X` is Lebesgue
  measurable.
- "**Every `X` with `|X| < 2^ℵ₀` has proportion 0 in every
  Lebesgue-extending numerosity**" (call it `S_num`) is equivalent to
  `non(N) = 2^ℵ₀`. A set of size below the continuum contains no closed
  set of positive measure, so its inner measure is 0.

Then:

- CH ⇒ `S_num`, because those sets are countable.
- MA ⇒ `S_num` with ¬CH.
- `S_num` holds in the Cohen model, where `non(N) = 𝔠`.
- `S_num` fails in the random model (`ℵ₂` random reals over `L`), where
  `ℝ ∩ L` has size `ℵ₁` and is not null **[classical]**.

This is the meaningful CH analogue. "Fewer than continuum many points"
(Cantor) and "negligible part" (Euclid with proportions) agree under CH.
Whether they agree in general is independent of ZFC.

### 3.4 Freiling's darts counted by numerosity

**Theorem 10 (ZFC). [paper; finite count: script (3)]** Let `U` be any
fine ultrafilter on `Fin(Ω)` and `≺` any linear order of `Ω`. Put
`S_≺ = {(x, y) : y ≼ x}`. Then
`n²_U(S_≺) = n_U(Ω)(n_U(Ω) + 1)/2`, so its proportion in the plane is
exactly ½.

*Proof.* `|S_≺ ∩ F²| = |F|(|F| + 1)/2` for every finite `F`, whatever the
order. ∎

Now take `Ω = [0, 1]` and a `U` whose proportion extends Lebesgue measure
(Theorem 7, applied to any Banach extension).

- **Under CH**, let `≺` have type `ω₁`. Each vertical section of `S_≺` is
  countable, so it has proportion 0. Each horizontal section is
  co-countable, so it has proportion 1. The iterated proportions are 0
  and 1, and the joint part–whole count is ½. Sierpiński's set, which is
  Freiling's counterexample, now has a definite size, and it is the
  symmetric value.
- **The same happens whenever `non(N) = 𝔠`**, CH or not, with `≺` of type
  `𝔠`, since initial segments are then null.
- **In the random-real model** no `Z ⊆ [0, 1]²` has null vertical and
  co-null horizontal sections. Friedman ("A consistent Fubini–Tonelli
  theorem for nonmeasurable functions", Illinois J. Math. 1980) shows
  there that if both iterated integrals of a bounded function exist, they
  agree **[classical, from memory]**.

**Reading.** Freiling's argument has two steps: "by symmetry the second
dart is as likely to come first as the first" and "throw one dart, then
the other". Numerosity proves the first step in ZFC: the joint count is
always ½. CH, or more generally `non(N) = 𝔠`, only makes the *iterated*
counts 0 and 1. So the darts argument breaks exactly at Fubini, which
matches PR #52's conclusion ("nameable from" is not a measurable relation).
Numerosity adds the size of the break, ½ against 0 and 1, and shows it is
a finite counting identity. That links to `FINITE-SHADOWS-OF-CH.md`, which
found that the finite shadows of CH equivalents are pure counting.

### 3.5 How rare decided comparisons are

Window counting is the natural everyday way to compare sizes, and one
expects undecided cases to be found "infinitely so". This section makes
both points precise. Prop 4 says a comparison of `A, B ⊆ ℕ` is decided
by every numerosity iff one counting function eventually stays ahead.
How often does that happen?

**Proposition 12 (almost every comparison is undecided). [paper; script
(5)]** Choose `A ⊆ ℕ` by independent fair coin flips. With probability 1,
`c_A(n) - c_{ℕ∖A}(n)` is positive for infinitely many `n` and negative
for infinitely many `n`. So `A` against its complement is decided by no
convention-free rule. The same holds for two independent random sets
`A, B`. The same holds in the sense of category: the set of such `A` is
comeagre.

*Proof.* `S_n = c_A(n) - c_{ℕ∖A}(n)` is a simple random walk. The law of
the iterated logarithm gives `limsup S_n/√(2n log log n) = 1` and
`liminf = -1`. For category: given any finite initial segment of `A`, a
long block of members, or of non-members, pushes `S_n` to either sign.
So the set of `A` whose lead changes sign infinitely often is a dense
`G_δ`. ∎

**Proposition 13 (no choice of checkpoints rescues it). [paper]** Let
`D ⊆ ℕ` be any infinite set of checkpoints. For almost every random `A`
there are nonprincipal ultrafilters `U, U'`, both containing `D`, with
`num_U(A) > num_U(ℕ∖A)` and `num_{U'}(A) < num_{U'}(ℕ∖A)`.

*Proof.* The event "`S_n > 0` for infinitely many `n ∈ D`" is invariant
under finite permutations of the coin flips. By Hewitt–Savage it has
probability 0 or 1. Its probability is at least
`limsup_{n∈D} P(S_n > 0)`, which is close to ½ for large `n`
(reverse Fatou). So the probability is 1, and by symmetry the same holds
for `S_n < 0`. Then `D ∩ {n : S_n > 0}` is infinite, so some nonprincipal
`U` contains it, and that `U` also contains `D`. The same works for the
other sign. ∎

**Reading.** "Infinitely so" is a theorem in the strongest form
available. The comparisons that window counting settles form a `Σ⁰₂` set
of pairs (Prop 4). That set is null and meagre. Restricting where you are
allowed to look (`D`), for example to factorials or powers of 10, does
not shrink the undecided part. This is *concept indeterminacy*
(§3.2): nothing about the universe is unknown. It is not CH-type
independence.

### 3.6 The repaired ruler

What part–whole size can be made to decide, by choosing the convention
well.

**Proposition 14. [paper; classical in spirit, cf. Benci–Di Nasso]**

1. *(Density.)* If `A, B` have natural densities `d_A < d_B`, then
   `num_U(A) < num_U(B)` for every nonprincipal `U`. Reason:
   `c_B(n) - c_A(n) ~ (d_B - d_A) n → ∞`. And for any `U`,
   `st(num_U(A)/num_U(ℕ)) = d_A`. So evens beat primes, `1/2` against
   `0`, under every convention.
2. *(Residue classes.)* Let `U` contain `mℕ` for every `m ≥ 1`. Such `U`
   exist, since these sets have the finite intersection property. Then
   `num_U(mℕ + r) = num_U(ℕ)/m` *exactly*, for every `m` and every
   `0 ≤ r < m`. Reason: at every checkpoint `n ∈ mℕ` each residue class
   has exactly `n/m` members up to `n`. So evens and odds are equal, and
   so are the three classes mod 3. This fixes the evens/odds case from
   §2.5.
3. *(Shifts cannot be fully repaired.)* For every `A ⊆ ℕ`,
   `c_{A+1}(n) = c_A(n-1)`, so `num_U(A+1) = num_U(A) - 1` if
   `A ∈ U` (as a set of checkpoints) and `num_U(A+1) = num_U(A)`
   otherwise. Part–whole forces this: `ℕ + 1 ⊊ ℕ`. So shift invariance
   fails for exactly the sets in `U`, and no convention makes every shift
   size-preserving.
4. *(What stays open.)* Equal-density comparisons whose lead keeps
   swapping. That includes almost every pair (Props 12, 13), and the
   odd-digit / even-digit split. That split has no density: its share
   oscillates between about 9% and about 91%. A convention decides
   these, but the repaired ruler gives no reason to prefer one verdict
   over the other.

**Upshot.** The best part–whole ruler is Cantor-free, density-correct and
residue-correct, and it is strictly finer than density. Beyond those, its
verdicts on a measure-one, comeagre set of comparisons are conventions.
For sets of reals the analogue of "density" is length (§3.3). Choose
the convention so that proportions extend length (Theorem 7 with any
Banach extension). Then the ruler gives `[0,1) < [0,2)` with proportions
1 against 2. It gives `[0,1)∖ℚ < [0,1)` strictly, by part–whole, with
proportion 1 for both, so the loss is infinitesimal. Without that choice,
the share of `ℚ` in `[0,1)` can be anything (Prop 6). And once you demand
that countable sets, or all Cantor-small sets, get proportion 0, you are
in Prop 9. That is exactly where CH-type independence (`non(N) = 𝔠`)
re-enters.

### 3.7 Can "undecided" just mean "the same size"?

A natural proposal: if no
convention-free rule says which of two sets is bigger, call them the same
size. It is worth testing, because it would remove the need for any
convention.

**Proposition 15. [paper]** Write `A ≈ B` for "neither `c_A ≤ c_B`
eventually nor `c_B ≤ c_A` eventually". `≈` is not transitive, so it is
not a notion of equal size. Even the repaired relation "`A < B` if
decided, else `A = B`" violates transitivity.

*Proof.* Let `B` be a random set (Prop 12), let `A` be the even numbers,
and let `C = A ∪ {1}`. The lead of `B` over `A` swings by unboundedly
large amounts in both directions (law of the iterated logarithm, since
`c_B(n) - n/2` is a random walk divided by 2). So `B ≈ A`, and also
`B ≈ C`, because adding one point moves the lead by at most 1. But
`A ⊊ C`, so `A < C` is decided by part–whole. ∎

**The closest repair.** Call `A ~ B` if `|c_A(n) - c_B(n)|` stays bounded.
That *is* an equivalence relation. But it gives up strict part–whole for
finite differences, since `A ~ A ∪ {1}`. It still leaves a random set and
its complement neither `<` nor `~`, because the lead is unbounded in both
directions. So no reading of "undecided" turns window counting into a
total, transitive size that keeps part–whole. Every option drops one of
**totality**, **transitivity** or **part–whole**, or else brings in an
arbitrary convention (an ultrafilter). This is the part–whole version of
Galileo's dilemma, one level down.

**Changing the window.** Every way of placing checkpoints or windows is a
choice of `D` in Prop 13, or of the ultrafilter. For sets with a density,
growing windows all agree. For the odd-digit/even-digit split, windows
ending at `10^{2k}` say one thing and windows ending at `10^{2k+1}` say
the other. For a random set, Prop 13 says every window scheme still sees
both verdicts infinitely often. So yes, changing the window changes the
answer, and that dependence is exactly the convention that numerosity
makes explicit.

## 4. Where this puts numerosity, in one table

| coordinate (`ASSUMPTION-COST-SCALE.md`) | Cantor cardinality on `P(ℕ)` | numerosity on `P(ℕ)` | numerosity with σ-additive proportion on `P([0, 1])` |
|---|---|---|---|
| consistency strength | ZF | ZF (horizontal) | a measurable cardinal |
| choice over ZF | none | a non-Baire set (Thm 1); ≤ one nonprincipal ultrafilter | — |
| definability | arithmetic | `Δ¹₂` in `L` and Sacks models; not projective under PD (Thm 3) | — |
| naming power added | none | canonical core: none (Prop 4); one fixed choice: any real (Prop 5) | — |
| effect on CH | CH is its question | none on the core; CH-like independence through `S_num` ⇔ `non(N) = 𝔠` (Prop 9) | refutes CH (Thm 8) |

## 5a. Second pass: the Laver test for Conjecture 11

Written 2026-11-29, the first open step on the checklist.

**Proposition 16 (dominating reals split every ground set). [paper]** Let
`M ⊆ N` be models of ZFC with `d ∈ N` dominating `ω^ω ∩ M`, `d`
increasing. Put `a_0 = 0`, `a_{n+1} = d(a_n) + 1`, and let `X_d` be the
union of the intervals `[a_{2n}, a_{2n+1})`. Then `X_d` and `ω ∖ X_d` both
meet every infinite `Y ∈ M`. So no nonprincipal ultrafilter of `M`
generates an ultrafilter in `N`.

*Proof.* For `Y ∈ M` let `g_Y(k)` be the least element of `Y` above `k`.
Then `g_Y ∈ M`, so `d(k) ≥ g_Y(k)` for all large `k`. Hence each interval
`[a_n, a_{n+1})` with `n` large contains an element of `Y`, so `Y` meets
both even-indexed and odd-indexed intervals infinitely often. ∎

**Corollary 17 (the Laver model is a decisive test). [paper]** Let `W` be
the `ω₂`-length countable-support Laver iteration over `L`. Every real `b`
of `W` lies in an intermediate model `W_α`. The Laver real added at stage
`α` dominates `W_α ⊇ L[b]`. By Prop 16, no ultrafilter of any `L[b]`
generates an ultrafilter in `W`. So in `W` Conjecture 11 says exactly:
**there is no `Δ¹₂` nonprincipal ultrafilter in the Laver model.**

**What the definability gives for free. [paper]** Let `U` be `Δ¹₂(a)` in
any `V`, defined by a `Σ¹₂` formula `φ(X, a)`. For every inner model `M`
containing `a`, Shoenfield absoluteness gives
`U ∩ M = {X ∈ M : M ⊨ φ(X, a)}`. That set lies in `M`, and it is an
ultrafilter of `M` because it is the restriction of one. So step 1 of the
"only if" direction (`U ∩ L[a] ∈ L[a]`) is automatic, and all the content
is in step 2 (does it generate `U`?). In the Laver model step 2 fails for
every `b` (Cor 17). So the test is sharp.

**Why regularity properties cannot settle it. [paper; corrected in
`LAVER-COMPLEMENTATION.md` §1: true for the coding `x ↦ ran x` below, false
for an interval coding, and Laver regularity does settle the Laver case]** An ultrafilter
fails the Baire property (Theorem 1) and Lebesgue measurability
(Sierpiński). But it has the Ramsey property trivially: take `H ∉ U`, then
`[H]^ω ∩ U = ∅`. It is also Laver-measurable: for any Laver tree `T`,
split all the successor sets of `T` by one set `Z`, keep the one of `Z`,
`ω ∖ Z` that is not in `U`, and prune `T` to it. Every branch then has
range outside `U`. In the Laver model, `Δ¹₂` sets need not have the
Baire property (there are no Cohen reals over `L`) and need not be
measurable (there are no random reals over `L`). So the Judah–Shelah and
Brendle–Löwe characterisations say nothing about ultrafilters there. A
proof either way needs an idea specific to ultrafilters.

**A literature reformulation. [source: abstract only]** Schilhan,
"Coanalytic ultrafilter bases" (arXiv 1912.09138), abstract: "the
existence of a `Δ¹_{n+1}` ultrafilter is equivalent to that of a `Π¹_n`
ultrafilter base". The same abstract says there is no coanalytic base for
a Ramsey ultrafilter, while in `L` there are `Π¹₁` P-point and Q-point
bases. So the test question becomes: **does the Laver model have a
coanalytic (`Π¹₁`) ultrafilter base?**

**Structure a `Π¹₁` base would have to have. [paper]** Suppose `B` is a
`Π¹₁(a)` base for an ultrafilter in `W`, with `a ∈ W_α`. "`B` generates an
ultrafilter" is `∀X ∃Y (Y ∈ B ∧ (Y ⊆* X ∨ Y ⊆* ω∖X))`, which is `Π¹₃` and
so downward absolute to every `W_β` (`β ≥ α`). By Mostowski,
`B^{W_β} = B ∩ W_β`. So `B ∩ W_β` is a base for an ultrafilter `U_β` of
`W_β`, and the `U_β` cohere (`U_γ ∩ W_β = U_β`). By Prop 16 each step
`β → β+1` needs new base elements that decide `X_{d_β}`. So a `Π¹₁` base
in `W` is a single coanalytic definition that, at each of `ω₂` stages,
picks out new reals deciding the stage's own Laver real. The next attack
is to show such a pick is impossible. A `Π¹₁(a)` real in `W_β[d_β]` that
decides `X_{d_β}` would carry information about `d_β`. The candidate tool
is the Laver property: every new real is captured, along a ground
function, by small ground slaloms. The hope is to show that the set of
`Y ∈ B ∩ W_β[d_β]` with `Y ⊆* X_{d_β}` and the set with
`Y ⊆* ω ∖ X_{d_β}` are both nonempty, or both empty. Either would be a
contradiction.

**Also found: Q1.** Solovay, "Definability of measures and ultrafilters"
(JSL 42, 1977), opening extract: "Nonprincipal ultrafilters are harder to
define in ZFC, and harder to obtain in ZF + DC, than nonprincipal
measures" **[source: extract only]**. That points to a ZF + DC model with
a diffuse measure on `P(ω)` and no nonprincipal ultrafilter. If so, the
open part of Q1 is whether numerosity behaves like the measure or like
the ultrafilter.

## 5b. Follow-up pass: sources checked (after the freeze)

Written 2026-11-29, as the follow-up requested after PR #56 merged
("Continue"). It checks the cited sources and records what they change.
Each item says what was read.

### 5b.1 Checked: the Cohen and random rows (Thms 3.4, 3.5)

Fischer–Friedman–Khomskii (Cichoń's diagram and regularity, 2014), Thm 2.4,
attributed to Judah–Shelah 1989 **[source]**:

- `Δ¹₂(Baire) ⇔ ∀r ∃x (x Cohen over L[r])`
- `Δ¹₂(measure) ⇔ ∀r ∃x (x random over L[r])`

So Thms 3.4 and 3.5 hold as stated. Schilhan, "Coanalytic ultrafilter
bases" (arXiv 1912.09138), proves them directly and more strongly
**[source, full text]**:

- Cor 6.4: "assume that there is a Cohen, a random or a Silver real over
  `L[r]`. Then there is no `Δ¹₂(r)` ultrafilter". In particular a `Δ¹₂(r)`
  ultrafilter implies `ω₁ = ω₁^{L[r]}`.
- Cor 6.5: there is no `OD(ℝ)` ultrafilter, so none projective, after adding
  `ω₁` Cohen reals (finite support), random reals (measure product), or
  Silver reals (countable support).

So the Cohen and random rows of the §2.4 table hold for every numerosity
definable from ordinals and reals, not only `Δ¹₂` ones. **Status:
proved.**

### 5b.2 Schilhan's equivalence, exactly

Schilhan Thm 1.4 **[source]**: for every `r ∈ 2^ω` and `n ∈ ω`, there is
a `Δ¹_{n+1}(r)` ultrafilter iff there is a `Π¹_n(r)` ultrafilter base.
This is existence only: the proof builds a base for the Fubini square
`U ⊗ U`, not for `U`. Also:

- Thm 1.1: there is a `Π¹₁` base for a P-point in `L`.
- Thm 1.3 (ZFC): there is no `Π¹₁` base for a Ramsey ultrafilter.
- Thm 7.1: `cov(M), cov(N), 𝔟 ≤ 𝔲_B ≤ 𝔲`, where `𝔲_B` is the Borel
  ultrafilter number.
- A remark: a coanalytic ultrafilter base forces `𝔲_B = ℵ₁`.

### 5b.3 New: the `ω₂` Laver model has no nameable numerosity

**Theorem 18. [paper, from the source statements in 5b.2]** In the
`ω₂`-length countable-support Laver iteration over `L` there is no
boldface `Δ¹₂` nonprincipal ultrafilter, and so no `Δ¹₂` numerosity.

*Proof.* In that model `𝔟 = ℵ₂` **[classical: Laver reals are
dominating, and the iteration has length `ω₂`]**. By Thm 7.1,
`𝔲_B ≥ 𝔟 = ℵ₂`. A `Δ¹₂(r)` ultrafilter gives a `Π¹₁(r)` ultrafilter base
by Thm 1.4. That base forces `𝔲_B = ℵ₁`, by the remark: a `Π¹₁(r)` set is
a union of `ℵ₁` Borel sets, its constituents. That is a contradiction. ∎

**Corollary 19. [paper]** If a `Δ¹₂(r)` numerosity exists, then
`𝔟 = cov(M) = cov(N) = ℵ₁` and `ω₁ = ω₁^{L[r]}`. This is a cardinal
invariant necessary condition for nameable part–whole size. It is
consistent with both values of the continuum, since all three invariants
are `ℵ₁` in the `ω₂` Sacks model, which has one (Thm 3.3).

**What this does to Conjecture 11.** The `ω₂` Laver model has no
inner-model ultrafilter that survives (Cor 17) and no `Δ¹₂` ultrafilter
(Thm 18). So **the conjecture passes the Laver test.** The test now moves
to the `ω₁`-length Laver model, where CH holds and `𝔟 = ℵ₁`, so Thm 18
does not apply. Cor 17 still kills every inner-model ultrafilter there,
so the conjecture again predicts none. This is the same model `W₁` that
the escapee thread (PR #57 §8) studies. There, every new real at a
successor stage constructs that stage's Laver real (Groszek 1987 Thm 7,
as relayed from that thread).

### 5b.4 Partly checked: the Sacks row (Thm 3.3)

- **One step is checked.** Miller, "Ultrafilters with property (s)"
  (arXiv math/0310438), says "P-points are preserved by superperfect set
  forcing (and hence by Sacks forcing also)". He cites his own "Rational
  perfect set forcing" (1984), and Baumgartner–Laver 1979 for selective
  ultrafilters **[source]**.
- **The iteration step is still conditional.** Chodounský–Guzmán–Hrušák
  (arXiv 2110.07945), introduction: "preserving P-ultrafilters is a
  property which behaves well with countable support iteration of proper
  posets" **[source]**. That is the right theorem, but I have not read
  the primary statement (Shelah, *Proper and Improper Forcing* VI).
- **The P-point hypothesis is essential.** Miller's Question 8 asks
  whether an ultrafilter preserved by one Sacks real survives a two-step
  Sacks iteration, and it is open there. The `L`-ultrafilter of Thm 3.2
  is a P-point, so the general iteration theorem applies to it.

**Status: conditional on the primary iteration theorem.**

### 5b.5 A correction to §2.1: richer numerosities have a real price

§2.1 says numerosity costs no consistency strength. That is right for the
*elementary* numerosities used in this note (singletons count 1,
additivity), which need one nonprincipal ultrafilter. The numerosity
theories in the literature ask for more, and their price is not zero:

- Blass–Di Nasso–Forti, "Quasi-selective ultrafilters and asymptotic
  numerosities" (arXiv 1011.2089): "asymptotic numerosities exist if and
  only if there exist quasi-selective ultrafilters". Quasi-selective
  ultrafilters are P-points, and "not even the existence of P-points can
  be proven in ZFC" **[source]**.
- Wenmackers (arXiv 2408.03344) reports that the α-numerosity axioms
  "require a specific type of free ultrafilter, called a selective
  ultrafilter". The SEP supplement on numerosities likewise defines them
  with a Ramsey ultrafilter **[source]**.

**Proposition 20. [paper, from classical ingredients]** The existence of
asymptotic numerosities (Blass–Di Nasso–Forti) is independent of ZFC.

- CH implies it: CH gives a selective ultrafilter, and selective
  ultrafilters are quasi-selective.
- It fails in Shelah's model with no P-points **[classical]**.

So the part–whole theories that people actually use are not horizontal
on the cost scale in the way elementary numerosity is. Their existence is
a CH-flavoured question: CH implies it, and some models of ZFC refute it.
That is a second place, besides Prop 9, where CH reaches numerosity.

### 5b.6 Not checked, and why

- **Friedman 1980** (Thm 10 contrast): the journal page served a bot
  challenge. Shipman (Trans. AMS 1990) cites it but does not restate its
  model. Still conditional.
- **Solovay 1977** (Q1): paywalled. Only the extract in §5a has been read.
- **Di Nasso–Forti, Trans. AMS 2010**: the role of `cov(B) = 𝔠 < ℵ_ω`
  remains unread.
- **Prop 14.2 attribution**: no source found that picks the ultrafilter to
  contain every `mℕ`. Wenmackers notes that `α/2 - 1` is also admissible
  for the evens, which matches Prop 14 (it depends on whether `U ∋ 2ℕ`).
  The attribution "cf. Benci–Di Nasso" should read "in the spirit of".

### 5b.7 Novelty check for Props 12–15

Wenmackers's 2024 survey of five size notions for subsets of `ℕ` states
the bijection/part–whole dilemma (after Mancosu 2009) but proves no
impossibility theorem. It notes that almost every subset of `ℕ` has
density ½. That is consistent with Prop 12, where the density is ½ but
the comparison with the complement is still undecided. I did not find
Props 12–15 stated. They are elementary and probably folklore, so treat
novelty as unclaimed.

## 5. Next attacks

In order of how soon each could close:

1. **Conjecture 11, "only if".** Cohen and random models pass (Theorem
   3.4, 3.5). Both use the same pattern: generic reals over every `L[a]`
   make all `Δ¹₂` sets regular. The conjecture predicts that in any model
   where *neither* Cohen nor random reals exist over some `L[a]`, a
   `Δ¹₂` ultrafilter exists only through a surviving `L[b]`-ultrafilter.
   First step: take a `Δ¹₂(a)` ultrafilter `U`. Show that `U ∩ L[a]` is in
   `L[a]` (a Shoenfield absoluteness argument on the `Σ¹₂` definition) and
   that it generates `U`. The second claim is the real content. The
   sharpest test is the Laver iteration over `L`. It adds no Cohen reals,
   and I recall (unchecked) that it destroys every ground P-point. If it
   does, and a `Δ¹₂` ultrafilter exists there anyway, the conjecture is
   false.
2. **Q1, literature first.** Read Pincus–Solovay, "Definability of measures
   and ultrafilters" (JSL 1977), for a ZF model with a diffuse finitely
   additive measure on `P(ω)` but no nonprincipal ultrafilter. If one
   exists, ask whether numerosity sits with the measure or with the
   ultrafilter. The circularity noted in §2.2 suggests it sits with the
   ultrafilter.
3. **Invariant numerosity naming (attack (c)).** Define `N_inv(n)` as the
   largest number named in `n` symbols by a formula of second-order
   arithmetic plus a numerosity predicate, whose value is the same for
   every numerosity. Show it lies exactly on the `Σ²₁ ∧ Π²₁` rung of
   `CH-PRICE-BOTH-SIDES.md`. Then compare its CH-dependence with
   Proposition A of `AXIOMS-THAT-DECIDE-CH.md`. A first concrete question:
   is `S_num` (equivalently `non(N) = 𝔠`) expressible in that language with
   fewer symbols than CH's 535 in Rayo's language?
4. **A finite shadow of Theorem 10.** For `F` of size `m` with a random
   order, how far can the fraction of pairs with `y ≺ x` be from ½ when
   "sections" are restricted to sets of size `≤ s`? This is the
   numerosity version of the finite dart computation in PR #52 §6. Add it
   to `numerosity/finite_checks.py`.
