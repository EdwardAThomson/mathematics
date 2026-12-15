# CH as a compression law for names of reals

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](README.md).

> **Review status, 2026-11-30 (J1): the headline conjecture is not proved by
> the current argument.** Lemma 49 is false as stated; Lemma 47's arbitrary
> limit representation and the uniform fusion also have unresolved gaps.
> Consequently Theorem 50 does not discharge the hypotheses used in the
> Theorem 41 / Lemma G′ / Theorem 16 route. See the
> dependency status and its pinned J1
> report. This does not refute the conjecture or the conditional reductions.
> Historical passes below are retained with current qualifications; no
> proof repair or Jensen work is undertaken by this status update.

Written 2026-11-29. Idea 2 from the CH thread: in `L` every real is named by
a countable ordinal (its position in the order in which `L` builds reals), so
CH there looks like "the reals compress into `ω₁` codes". This note makes that
precise, proves where it holds and where it breaks, and finds that the
compression reading of CH behaves very differently from CH itself.

Builds on `BIG-NUMBERS-AS-COMPRESSION.md` (names as messages plus a decoder),
`CH-AND-NAMING.md`, `AXIOMS-THAT-DECIDE-CH.md` §4a (Proposition A: CH proves
no new `ℒ₂` sentence) and `SECOND-ORDER-RECORDS-ACROSS-UNIVERSES.md` (the
universes `L`, `L[c]`, `L[0#]`, `L[a]`).

Tags as elsewhere: **[classical]** standard, cited from memory; **[paper]**
argued here, not independently checked; **[expected]** believed but not
checked against a source; **[open]**.

## 0. In plain language

- **The compression law.** Say a real is *compressible at level `k`* if some
  formula of complexity `Σ_k`, read in the hereditarily countable sets,
  picks it out from one countable ordinal. Write `Λ_k` for the compressible
  reals at level `k` and `Λ` for all of them. The law `Comp_k` says every
  real is compressible at level `k`. It implies CH at once: there are only
  `ℵ₁` pairs (formula, countable ordinal). Unlike CH, it is a single
  sentence of second-order arithmetic (§1).
- **Level 1 is exactly Gödel's `L`.** In *every* universe, the reals
  compressible at level 1 are exactly the constructible reals (Theorem 2).
  So level-1 compression is the statement "every real is constructible".
- **CH and compression come apart in both directions that matter.**
  Adding one Cohen real to `L` keeps CH but destroys compression at every
  level: only the old constructible reals stay compressible (§3).
  Large cardinals go much further: with infinitely many Woodin cardinals,
  only *countably* many reals are compressible at any level. That holds
  whether CH is true or false, and it stays true in every forcing extension
  (Theorem 4). So large cardinals refute the compression reading of CH
  outright, though they cannot decide CH.
- **Strong axioms push the decoder up one level at a time.** With `0#`, or
  Jensen's real, or a measurable cardinal in `L[U]`, compression fails at
  level 1 and holds at level 2. With `n` Woodin cardinals in the canonical
  model `M_n`, it holds at level `n+1` (§4). Each strengthening costs the
  decoder one quantifier. This matches the one-level jumps in second-order
  naming records found in `SECOND-ORDER-RECORDS-ACROSS-UNIVERSES.md`.
- **Where CH can come from, inside second-order arithmetic.** No
  `Σ¹₃` sentence can imply CH (Theorem 5). The `Π¹₃` sentence "every real
  is constructible" does, so `Π¹₃` is the exact threshold. Every `Π¹₃`
  sentence that implies CH must also imply a weak form of compression: for
  some real `r`, no real is Cohen-generic or random over `L[r]` (Theorem 6).
- **Second pass (§7a).** A cleaner proof of Theorem 6 forces over `L[r]`
  instead of over the universe, and it needs only *one* `r`. So a `Π¹₃`
  sentence that implies CH implies that, for *every* real `r`, `L[r]` has
  no Cohen-generic, random, or Sacks-product-generic real over it. It also
  implies `ω₁^{L[r]} = ω₁` for every `r`, so in particular no real has a
  sharp (Theorem 8, Corollary 9).
- **The test model, settled by the literature (§7c).** Iterating Sacks
  forcing `ω₁` times over `L` gives a CH universe that passes every test
  above, yet no single real constructs all reals. Schilhan (2025) proves
  that this universe and the `ω₂` version, where CH fails, agree on all
  `Σ¹₄` sentences. So no `Π¹₃` or `Π¹₄` sentence true there implies CH, and
  this model is not a counterexample. It does satisfy a `Π¹₅` sentence that
  implies CH (Proposition 11, now checked against the degree structure
  stated in that paper). So for this model the threshold is exactly
  `Π¹₅`.
- **The next attack.** Conjecture: a `Π¹₃` sentence implies CH only if it
  implies `∃r (ℝ ⊆ L[r])`. Using Ikegami's and Schilhan's theorems, this
  now reduces to one preservation lemma about countable Sacks iterations
  over an arbitrary universe in which no real constructs all reals (§7c,
  Lemma G′). The step-by-step proof of that lemma fails (§7d), but
  Ikegami's general theorem applied to countable iterations reduces it to
  a Mansfield–Solovay theorem for iterated perfect sets (Theorem 18).

| universe or axiom | CH | lightface compression | reals compressible at level 1 | all compressible reals `Λ` |
|---|---|---|---|---|
| `L` | yes | level 1 | all | all |
| `L` + σ-closed forcing (adds no reals) | yes | level 1 | all | all |
| `L[c]`, `c` Cohen over `L` | yes | none | `ℝ ∩ L` (`ℵ₁` many, meagre, null) | `ℝ ∩ L` |
| `L` + `ℵ₂` Cohen reals | no | none | `ℝ ∩ L` | `ℝ ∩ L` |
| `L[a]`, Jensen's real | yes | level 2, not 1 | `ℝ ∩ L` (`ℵ₁` many) | all |
| `L[0#]` | yes | level 2, not 1 | `ℝ ∩ L` (countable) | all |
| `L[U]`, a measurable | yes | level 2, not 1 [classical] | countable | all |
| `M_n`, `n` Woodins | yes | level `n+1` [classical] | countable | all |
| PD, e.g. ω Woodins (any forcing extension) | either | none | countable | countable |

## 1. Definitions

Work in a universe `W` of ZFC. `H = H(ω₁)^W` is the set of hereditarily
countable sets. Sets of reals definable over `H` without parameters are
exactly the lightface projective sets, and `Σ_k` over `H` corresponds to
`Σ¹_{k+1}` **[classical]**.

**Definition.** For `k ≥ 1`, a *level-`k` name* of a real `x` is a pair
`(φ, α)` where `φ(y, ξ)` is a `Σ_k` formula of set theory with no
parameters, `α < ω₁`, and `x` is the unique `y ∈ H` with `H ⊨ φ(y, α)`.

- `Λ_k^W` is the set of reals with a level-`k` name, and `Λ^W = ⋃_k Λ_k^W`.
- `Comp_k` is the statement `Λ_k = ℝ`.
- The boldface versions `Λ_k(r)` and `Comp_k(r)` allow the real `r` as a
  parameter in `φ`.

**Lemma 1** [paper]. (a) `Comp_k` implies CH. (b) `Comp_k` holds iff there is
a single formula `F(y, ξ)` of complexity `Σ_k ∧ Π_k` that defines a function
from a subset of `ω₁` onto `ℝ`. (c) `Comp_k` holds iff `H` has a
parameter-free definable well-order of `ℝ` of type `ω₁`, with the
complexity of the definition rising by at most one quantifier between the
two forms. (d) `Comp_k` is a single sentence of second-order arithmetic.

*Proof.* (a) `x ↦` (least `(φ, α)` naming `x`) injects `ℝ` into
`ω × ω₁`. (b) Use the `Σ_k`-satisfaction formula for `H` and code
`(m, α)` as the ordinal `ω·α + m`. `F(y, ω·α+m)` says that the `m`-th
`Σ_k` formula holds of `(y, α)` and of no other `y'`. The uniqueness clause
is `Π_k`. (c) Given `F`, order reals by the least ordinal that `F` sends to
them. Conversely, given a definable well-order `≺` of type `ω₁`, the
`α`-th element is defined from `α`, since "the `≺`-predecessors of `y`
have order type `α`" quantifies only over countable objects. (d) By (b),
`Comp_k` is the statement that a fixed definition over `H` is onto, and
every statement about `H` translates into `ℒ₂` **[classical]**. ∎

So `Comp_k` is a *projective shadow* of CH. CH itself is not an `ℒ₂`
sentence, and by Proposition A of `AXIOMS-THAT-DECIDE-CH.md` it proves no new
`ℒ₂` sentence. `Comp_k` is an `ℒ₂` sentence that implies CH.

**The counting form.** Under `Comp_k`, let `ρ(x)` be the least ordinal `F`
sends to `x`. Then `R_γ = {x : ρ(x) < γ}` is countable for every `γ < ω₁`,
the sets `R_γ` increase with `γ`, their union is `ℝ`, and the whole family
is uniformly definable. This is the counting law: *the reals are an
`ω₁`-indexed increasing union of countable, uniformly definable pieces.*
It is also lossless as a compression. Let `K(x)` be the size of the
shortest parameter-free definition of `x` over `H`, and `K(α)` the same
for a countable ordinal. Then **[paper]**

```
|K(x) − K(ρ(x))| ≤ c_F     for every definable real x,
```

because `ρ` and its inverse are both definable by fixed formulas. Naming a
real costs the same as naming its code, up to a constant. In `L` this is
the precise form of "every real is its rank".

## 2. Level 1 is exactly `L`

**Theorem 2** [paper]. In every universe `W`, `Λ_1 = ℝ ∩ L`. With a parameter,
`Λ_1(r) = ℝ ∩ L[r]`.

*Proof.* `⊇`. Let `x ∈ L`. Its `<_L`-rank `ξ` is below `ω₁^L ≤ ω₁`. Let
`φ(y, ξ)` say "there is a countable `γ` with `y` the `ξ`-th real of
`L_γ` in `<_L`". This is `Σ_1` over `H`, since `L_γ` for countable `γ` is
in `H` and `M = L_γ` is `Δ_1`. The reals of any `L_γ` form an initial
segment of `<_L`, so `φ(·, ξ)` defines `x`.

`⊆`. Let `φ(·, α)` be a `Σ_1` definition of `x` over `H`. For any real `w`
coding a well-order of type `α`, `φ(y, α)` is equivalent to `ψ(y, w)` for
a fixed `Σ¹₂` formula `ψ` **[classical]**. Force over `W` with a collapse
`Col(ω, κ)`, `κ` large enough that `𝒫(Col(ω, α)) ∩ L` becomes countable.
In `W[H]` the statements "`ψ(x, w)`" and "`ψ(y, w)` only for `y = x`", for
a fixed code `w ∈ W`, are `Σ¹₂` and `Π¹₂`, so they still hold (Shoenfield).
So `x` is still the unique solution over `H(ω₁)^{W[H]}`. In `W[H]` pick
`g₁ × g₂` generic for `Col(ω, α) × Col(ω, α)` over `L`, and let `w_i ∈ L[g_i]`
be the code of `α` they produce. Then `x` is a `Σ¹₂(w_i)` singleton, so
`x ∈ L[w_i] ⊆ L[g_i]` by Shoenfield. Mutual genericity gives
`L[g₁] ∩ L[g₂] = L` **[classical]**, so `x ∈ L`. The boldface case is the
same with `L[r]`. ∎

**Corollary 3.** `Comp_1` holds iff every real is constructible, and
`Comp_1(r)` iff `ℝ ⊆ L[r]`. In particular, if `0#` exists, then `Λ_1` is
countable and `Comp_1` fails. This is the compression form of Mansfield's
theorem that a `Σ¹₂` well-order of the reals puts them all in `L`
**[classical]**.

## 3. CH without compression: a Cohen real

Let `c` be Cohen-generic over `L`. Then `L[c]` satisfies CH, and
**[paper]** `Λ^{L[c]} = ℝ ∩ L`. Every real with a name at any level is
ordinal definable in `L[c]`, because `H` is definable there.
`HOD^{L[c]} = L` by homogeneity of Cohen forcing **[classical]**. So
`Comp_k` fails for every `k`. The compressible reals are the old
constructible ones. There are `ℵ₁` of them, but they form a meagre, null
set.

The boldface law survives: `Comp_1(c)` holds, since `ℝ ⊆ L[c]`. So in `L[c]`
the reals do compress into `ω₁` codes, but only once you hand over the
generic real as a key. Adding `ℵ₂` Cohen reals instead kills both CH and
every boldface form, and the compressible reals are still `ℝ ∩ L`.

Adding no reals changes nothing. A σ-closed forcing over `L`, such as the
collapse that makes CH true "for free", preserves `H` and `ω₁`, so `Comp_1`
holds with the same formula.

This matches the naming records. `SECOND-ORDER-RECORDS-ACROSS-UNIVERSES.md`
Theorem 1 shows that `L` and `L[c]` have the same second-order record growth,
and here they have the same compressible reals.

## 4. Strong axioms move the decoder up

**`0#`.** In `L[0#]` every real is in `L[0#]`, and `0#` is the unique
solution of a `Π¹₂` formula `Sharp` (see the background to §2 of the
records note). So `φ(y, α) := ∃z (Sharp(z) ∧ y is the α-th real of L[z])`
has the form `∃z (Π_1 ∧ Σ_1)`, which is `Σ_2` over `H`. It names every real,
so `Comp_2` holds **[paper]**. `Comp_1` fails by Corollary 3, and `Λ_1 = ℝ ∩ L`
is countable.

**Jensen's real `a`.** `a` is a `Π¹₂` singleton and `ℝ ⊆ L[a]`, so the same
formula gives `Comp_2` **[paper]**. Here `ω₁ = ω₁^L`, so `Λ_1 = ℝ ∩ L` is
uncountable: `ℵ₁` many reals are compressible at level 1. Both `L[a]` and
`L[0#]` compress at level 2. They differ in how much compresses at level 1:
`ℵ₁` reals in `L[a]`, only countably many in `L[0#]`. The naming records
split the same way. `0#` out-names all of `L`'s second-order naming, while
for `L[a]` only a one-level bound is known (PR #50). §7 asks whether the
size of `Λ_1` is the right invariant.

**Measurables and Woodins.** `L[U]` has a `Σ¹₃` good well-order of the reals
(Silver) and the canonical model `M_n` with `n` Woodin cardinals has a
`Σ¹_{n+2}` one (Steel). This gives `Comp_2` and `Comp_{n+1}` there
**[classical, from memory]**. In both, sharps of reals exist, so `Λ_1` is
countable.

## 5. Large cardinals refute compression

**Theorem 4** [paper]. Assume projective determinacy. Then every `Λ_k` is
countable. So `Λ` is countable, and `Comp_k` and `Comp_k(r)` fail for every
`k` and `r`.

*Proof.* `Λ_k` is projective: "`x` has a level-`k` name" quantifies over
countable ordinals and uses `Σ_k`-satisfaction, all definable over `H`. Let
`ν(x)` be the lexicographically least `(α, m)` such that the `m`-th `Σ_k`
formula names `x` from `α`. Then `x ◁ y ⟺ ν(x) < ν(y)` is a projective
well-order of `Λ_k` whose proper initial segments are countable.

Suppose `Λ_k` is uncountable. Under PD every projective set has the perfect
set property **[classical]**, so `Λ_k` contains a perfect set `P`. Let
`h : 2^ω → P` be a homeomorphism, and let `≺` be the pull-back of `◁`.
Then `E = {(x, y) : x ≼ y}` is a projective subset of `2^ω × 2^ω`, so it
is Lebesgue measurable under PD **[classical]**. Each section
`{x : x ≼ y}` is countable, so null. So by Fubini `μ²(E) = 0`. Each section
`{y : x ≼ y}` is co-countable, so has measure 1, and Fubini gives
`μ²(E) = 1`. This is a contradiction. The boldface case is the same. ∎

Level by level, determinacy for sets about two levels above `Σ¹_{k+1}`
suffices. I have not pinned down the exact level.

**Corollary.** With infinitely many Woodin cardinals and a measurable
above them, PD holds in every set-forcing extension **[classical:
Woodin]**. So in every such extension, including the ones where CH is
forced true by a σ-closed collapse, only countably many reals are
compressible. Large cardinals leave CH open. Its compression reading, they
refute.

This is a precise sense in which large cardinals "prefer" ¬CH, without
deciding it. If CH holds in a universe with large cardinals, the
well-order of length `ω₁` cannot be defined in second-order arithmetic. It
needs a decoder at least at third order. In `V = HOD` universes, such as
the proposed `V = Ultimate L`, every real is ordinal definable, so
compression holds at the level of the whole universe. I expect, but have
not checked, that under large cardinals plus CH there is a well-order of
`ℝ` definable at about the `Σ²₁` level, which would pin the decoder at third
order **[expected]**.

## 6. Which second-order sentences can imply CH

**Theorem 5** [paper]. If `σ` is a `Σ¹₃` sentence (real parameters allowed)
and ZFC + `σ` is consistent, then so is ZFC + `σ` + ¬CH.

*Proof.* Let `W ⊨ σ`, `σ = ∃x θ(x)` with `θ` `Π¹₂`, witnessed by `x₀`. Add
`ℵ₂` Cohen reals. `θ(x₀)` is still true by Shoenfield absoluteness, so
`σ` holds and CH fails. ∎

The `Π¹₃` sentence `∀x (x ∈ L)` implies CH, because "`x ∈ L`" is `Σ¹₂`. So
`Π¹₃` is the least projective complexity at which a sentence can imply CH,
and the first example there is level-1 compression.

**Theorem 6** [paper]. Let `σ` be a `Π¹₃` sentence. If ZFC + `σ` proves CH,
then ZFC + `σ` proves: there is a real `r` such that no real is Cohen-generic
over `L[r]` and no real is random over `L[r]`.

*Proof (Cohen part).* Suppose `W ⊨ σ` and every `L[r]` has a Cohen real
over it in `W`. Write `σ = ∀x ψ(x)` with `ψ` `Σ¹₂`. Let `W[G]` add `ℵ₂`
Cohen reals, so CH fails there. We show `σ` holds in `W[G]`, which is a
contradiction.

If not, some `x ∈ W[G]` has `¬ψ(x)`, which is `Π¹₂`. The real `x` lies in
`W[c]` for one Cohen real `c` (a countable sub-product), and `¬ψ(x)`
holds there by Shoenfield. Write `x = τ[c]` for a name `τ ∈ W`, take a
condition `p ∈ c` with `p ⊩ ¬ψ(τ)` over `W`, and let `r` code `τ` and `p`.

*Claim:* `L[r] ⊨ p ⊩ ¬ψ(τ)`. Otherwise some `q ≤ p` in `L[r]` forces
`ψ(τ)` over `L[r]`. A `W`-generic `c' ∋ q` is also `L[r]`-generic. Then
`L[r][c'] ⊨ ψ(τ[c'])`, a `Σ¹₂` fact, so it holds in `W[c']`. But
`W[c'] ⊨ ¬ψ(τ[c'])` because `p ∈ c'`. Contradiction.

By hypothesis there is a real `c'' ∈ W` Cohen over `L[r]`, and moving
it by a finite change we can take `p ∈ c''`. Then `L[r][c''] ⊨ ¬ψ(τ[c''])`,
and since this is `Π¹₂` it holds in `W`. So `σ` fails in `W`, a contradiction.

The random part is the same with the measure algebra adding `ℵ₂` random
reals, using Borel-function names. If `r₁` works for Cohen and `r₂` for
random, `r₁ ⊕ r₂` works for both. ∎

So a `Π¹₃` route to CH must make the reals *nearly* compressible at level 1:
for some `r`, every real lies in a meagre Borel set coded in `L[r]` and in a
null Borel set coded in `L[r]`. The full law `ℝ ⊆ L[r]` is the extreme case.

**Corollary 7** [paper]. If ZFC + `σ` proves CH for a `Π¹₃` sentence `σ`,
then ZFC + `σ` proves that `ω₁` is not inaccessible to reals, that is,
`ω₁^{L[r]} = ω₁` for some real `r`.

*Proof.* If `ω₁^{L[r]} < ω₁` for every `r`, then each `L[r]` has only
countably many dense sets of Cohen forcing, so a Cohen real over it exists,
and Theorem 6's proof applies. ∎

## 6★. Main conjecture and its conditional proof route (condensed)

This section summarises §7–§7r. Those sections are the working log,
including the test models and the corrections. **Current status after J1:
the proposed proof has a false lemma and unresolved gaps.** The referee brief is at
`large-numbers/reviews/CH-AS-COMPRESSION-REFEREE-BRIEF.md`.

Write `H` for `∀r (ℝ ⊄ L[r])`, "no real constructs all reals".

**Main conjecture (not established by this sketch).** If `σ` is `Π¹₃` and ZFC + `σ` ⊢ CH, then
ZFC + `σ` ⊢ `∃r (ℝ ⊆ L[r])`. Equivalently, ZFC + ¬CH and ZFC + `H` prove
the same `Σ¹₃` sentences.

If established, together with Theorem 5 (no `Σ¹₃` sentence implies CH), this would say that
the strongest consequence a `Π¹₃` axiom can have, in the direction of CH,
is "some real constructs all reals". At `Π¹₅` this fails: Prop 11 gives
a CH-implying sentence that is true in the Sacks model. `Π¹₄` is open.

**The route.**

1. **Theorem 16 (§7c), conditional on Lemma G′.** Let `W ⊨ σ + H`. Lemma G′ (`W ≡_{Σ¹₃} W[s̄↾ω₁]`
   for the countable-support Sacks iteration) and Schilhan's Cor 3.5
   (`W[s̄↾ω₁] ≡_{Σ¹₃} W[s̄↾ω₂]`) put `σ` into a ¬CH universe.
2. **Theorem 41 (§7o), conditional on `M_λ`.** Lemma G′ follows from the *iterated
   Mansfield–Solovay lemma* `M_λ`: a `Σ¹₂(r)` set of `λ`-sequences that
   contains a strongly new sequence (each term not in `L[r, earlier
   terms]`) contains an iterated perfect set. The proof builds every
   witness inside `W` itself, using `H`.
3. **Prop 42 (§7o).** `M_n` for every finite `n`, by induction.
4. **Theorem 50 (§7q), unestablished after J1.** The proposed assertion is
   `M_λ` for every countable `λ`. The sketch runs a
   derivative on trees in `L[r]` with Mansfield's criterion ("section not
   contained in `L[r, u]`"), shows that strongly new sequences survive it
   (Lemma 48), and finishes with a fusion (Lemma 49). J1 finds the literal
   Lemma 49 false and the arbitrary-limit representation and uniform fusion
   incomplete. Theorem 50 therefore does not supply `M_λ`. The implication
   steps in items 1–2 were reviewed separately in J4. For the homogeneity
   step see §7f and for the current conditional route see [Theorem A](J1-STATUS-AND-CONDITIONAL-THEOREM.md).

**Historical test-model discussion (not a proof of the conjecture):** Cohen and
random (Cor 9), the Sacks model `W_S` (Schilhan), Jensen products
(Prop 24), and the countable-support Jensen iteration (§7j–§7n, which
found only `Σ¹₄` separations).

## 7. The next attack

*(First pass. §7a supersedes the reduction below: the Cohen step now needs
only one `r`, and the product plan in item 1 cannot work in the test model.)*

**Conjecture (CH from second-order arithmetic is compression).** If `σ` is a
`Π¹₃` sentence and ZFC + `σ` proves CH, then ZFC + `σ` proves
`∃r (ℝ ⊆ L[r])`, that is, `Comp_1(r)` for some real `r`.

Corollary 7 reduces this to universes `W` with `ω₁ = ω₁^{L[r]}` for some
`r`, in which no single real constructs all reals. The concrete step is to
rerun Theorem 6 with Sacks forcing in place of Cohen forcing:

1. **Lemma S (to prove).** If every `L[r]` has a Sacks-generic real over it
   in `W`, then `Π¹₃` sentences true in `W` stay true after a
   countable-support product of `ℵ₂` Sacks reals. The proof of Theorem 6
   goes through if every real of the product lies in the extension by a
   countable sub-product, and that sub-product has a generic over each
   `L[r]` in `W`. The first is standard for countable-support Sacks
   products. The second is the real content: it needs a generic for the
   countable product, not just for one Sacks real.
2. **Close the gap between "a Sacks generic over `L[r]`" and "a real
   outside `L[r]`".** The conjecture needs Lemma S under the weaker
   hypothesis `∀r (ℝ ⊄ L[r])`. The literature to read first is on
   characterising `Σ¹₃`-absoluteness for tree forcings by regularity of
   `Δ¹₂` sets: Brendle–Löwe (JSL 1999) and Ikegami (APAL 2010). I recall
   that the Sacks case involves "`∀r ∃x ∉ L[r]`" but have not read it.
3. **If that fails, look for a counterexample.** A countable-support
   iteration of length `ω₁` of a minimal-degree forcing over `L`, of the
   kind Kanovei and Lyubetsky use, gives a CH universe with no single real
   constructing all reals, which might avoid every Sacks-generic over `L`.
   A `Π¹₃` sentence true there that implies CH would refute the
   conjecture.

Two further lines, after the conjecture:

- **Records as a function of `Λ`.** In each case where we know whether
  second-order records move (`L[c]`, `L[0#]`), the records move exactly
  when the compressible reals change. Test: is the size of `Λ_1` (countable
  in `L[0#]`, `ℵ₁` in `L[a]`) what decides whether Jensen's real out-names
  all of `L`? A positive answer would turn the open same-level question of
  PR #50 into a counting question.
- **The `ℵ₂` analogue for forcing axioms.** I recall that BPFA gives a
  well-order of `ℝ` that is `Δ_1` over `H(ω₂)` from a parameter that is a
  subset of `ω₁` (Caicedo–Veličković 2006) **[expected]**. That is the
  same law one cardinal up: the reals compress into `ω₂` codes over
  `H(ω₂)`. Pricing `Comp` against that `ℵ₂`-compression in symbols is the
  compression version of an earlier idea (price both sides of CH).

## 7a. Second pass: transfer over `L[r]`, and the Sacks model

Written 2026-11-29, later the same night.

### A transfer lemma

**Theorem 8** [paper]. Let `σ = ∀x ψ(x)` be `Π¹₃`, with `ψ` `Σ¹₂`. Let
`W ⊨ σ`, let `r ∈ W` be a real and let `P ∈ L[r]` be a forcing. Suppose that
for every `p ∈ P` there is a filter `g ∈ W` with `p ∈ g` that is `P`-generic
over `L[r]`. Then `L[r] ⊨ (1 ⊩_P σ)`.

*Proof.* Otherwise some `p` forces `∃x ¬ψ(x)`, so some name `τ` has
`p ⊩ ¬ψ(τ)`. Take `g ∈ W` generic over `L[r]` with `p ∈ g`. Then
`L[r][g] ⊨ ¬ψ(τ[g])`. That is a `Π¹₂` fact, and `L[r][g]` is an inner model
of `W`, so it holds in `W` (Shoenfield). This contradicts `σ` in `W`. ∎

This is Theorem 6's argument with the forcing moved from `W` to `L[r]`, and
it is shorter. It pairs with a product to give a universe where CH fails.

**Corollary 9** [paper]. Let `σ` be `Π¹₃` with ZFC + `σ` ⊢ CH. Then ZFC + `σ`
proves, for **every** real `r`:

1. no real is Cohen-generic over `L[r]`;
2. no real is random over `L[r]`;
3. no filter is generic over `L[r]` for `S^{(ω)}`, the countable-support
   product of countably many Sacks forcings of `L[r]`;
4. `ω₁^{L[r]} = ω₁`. In particular no real has a sharp, and `ω₁ = ω₁^L`.

*Proof.* Let `Q` be Cohen forcing, the random algebra or Sacks forcing, all
computed in `L[r]`, and suppose `W ⊨ σ` contains a `Q^{(ω)}`-generic over
`L[r]`. For Cohen and random, `Q^{(ω)} ≅ Q`. Every condition of `Q^{(ω)}`
has a cone isomorphic to the whole, by an isomorphism in `L[r]`. So
generics through every condition exist, and Theorem 8 gives
`L[r] ⊨ 1 ⊩_{Q^{(ω)}} σ`.

Let `G` be generic over `L[r]` for the product of `ℵ₂` copies of `Q`,
finite support for Cohen, measure algebra for random, countable support
for Sacks. `L[r]` satisfies GCH, so this product preserves `ω₁` and adds
`ℵ₂` reals. For Sacks this is Baumgartner's theorem **[classical]**. Each
real of `L[r][G]` lies in `L[r][G↾A]` for a countable `A`, and `G↾A` is
`Q^{(ω)}`-generic. So `ψ` holds of it there, and so in `L[r][G]` (`Σ¹₂`
upward). So `L[r][G] ⊨ σ + ¬CH`, which is a contradiction.

For 4: if `ω₁^{L[r]} < ω₁`, then `L[r]` has only countably many dense sets
of Cohen forcing, so a Cohen real over `L[r]` exists, against 1. ∎

Theorem 6 is items 1 and 2 with "some `r`" in place of "every `r`".
Corollary 7 is the weak form of item 4. The two-generics proof of
Theorem 6 in §6 is still correct, but this one is stronger.

**Inner models** [paper]. `Π¹₃` sentences pass down to inner models, because
`ψ` is absolute. So if ZFC + `σ` ⊢ CH, then every inner model of a model
of `σ` satisfies CH. This is the same tool `CH-PRICE-BOTH-SIDES.md` (PR #53) uses
for `Π²₁`. Theorem 8 is the extension of this to universes that only
contain the countable pieces of a ¬CH model.

**What remains.** A model `W` of `σ` that the conjecture still has to handle
has all of these properties:

- `ω₁^{L[r]} = ω₁` for every `r`;
- no Cohen, random or `S^{(ω)}`-generic real over any `L[r]`;
- no single real constructs all reals.

### The test model: `ω₁` Sacks reals in a row

Let `W_S = L[G_{ω₁}]`, where `G_{ω₁}` is generic over `L` for the
countable-support iteration of Sacks forcing of length `ω₁`.

**Facts** [classical]: CH holds, `ω₁` is preserved, every real lies in
`L[G_δ]` for some `δ < ω₁`, and the iteration has the Sacks property.
**Recalled, not checked (R):** the constructibility degrees of reals in
`W_S` are exactly the degrees of the `G_δ`, `δ < ω₁`, in order. I believe
this is in Groszek's "Applications of iterated perfect set forcing" (APAL
1988), but I have not read it.

**`W_S` is in the remaining case** [paper, using R for the third item]:

- `ω₁^{L[r]} = ω₁^L = ω₁` for every `r`.
- By the Sacks property, every real of `W_S` lies in a closed set that is
  both nowhere dense and null and is coded in `L`. So no real is Cohen or
  random over any `L[r]`.
- A `Q × Q`-generic over `L[r]`, for any `Q` that adds a real, gives two
  reals with incomparable degrees over `L[r]`, because mutually generic
  extensions meet in `L[r]`. Under R the degrees are linearly ordered, so
  there is no `S^{(ω)}`-generic.
- `s_{δ+1} ∉ L[G_δ]`, so no real constructs all reals.

So products are dead in `W_S`, and the plan of §7 item 1 cannot work there.

**Proposition 10** [paper]. `Π¹₃` truth transfers *down* from `L^{S_{ω₂}}` to
`W_S`, since `W_S` is an inner model. The conjecture holds for every
`σ` true in `W_S` exactly when such a `σ` also holds in *some* ¬CH model.
The natural candidate is `L^{S_{ω₂}}`, which satisfies ¬CH.

**Proposition 11** [paper, conditional on R]. Let

```
σ_lin   = ∀x ∀y (x ∈ L[y] ∨ y ∈ L[x])                       (Π¹₃)
σ_ctbl  = ∀x ∃w ∀z (z ∈ L[x] → ∃n (z ∈ L[(w)_n] ∧ (w)_n ∈ L[z]))   (Π¹₅)
σ_count = σ_lin ∧ σ_ctbl
```

Then (a) ZFC + `σ_count` ⊢ CH; (b) `W_S ⊨ σ_count`; (c) in `W_S` no real
constructs all reals. So the conjecture's analogue for `Π¹₅` sentences is
false.

*Proof.* (a) `σ_lin` says that the constructibility degrees of reals form
a chain. `σ_ctbl` says that each degree has only countably many degrees
below it. A linear order whose initial segments are countable has at most
`ℵ₁` elements. Each degree `[x]` carries `|ℝ ∩ L[x]| ≤ ℵ₁` reals, because
`L[x] ⊨ CH` and `ω₁^{L[x]} ≤ ω₁`. So `|ℝ| ≤ ℵ₁`.
(b) Under R, the reals of `L[G_δ]` have degrees `[G_ξ]`, `ξ ≤ δ`. That is a
countable chain, listed by one real coding `⟨G_ξ : ξ ≤ δ⟩`.
(c) As above. ∎

*Complexity.* "`z ∈ L[y]`" is `Σ¹₂`. In `σ_ctbl` the matrix is a Boolean
combination of `Σ¹₂` formulas, under `∀x ∃w ∀z`, which gives `Π¹₅`. I have
not found a `Π¹₄` form. In `W_S` the witness `w` can be taken inside
`L[x]`, but bounding `∃w ∈ L[x]` still costs a `Σ₃` statement over
`L_{ω₁}[x]`.

`σ_lin` alone does not imply CH. Under the recalled analogue of R for the
`ω₂`-iteration, `L^{S_{ω₂}}` has linearly ordered degrees and ¬CH. So
`σ_lin` is a `Π¹₃` sentence true in both Sacks models, which is the kind of
sentence the conjecture is about.

### The question that decides the conjecture

**Question 12.** Do `W_S = L^{S_{ω₁}}` and `L^{S_{ω₂}}` satisfy the same
`Π¹₃` sentences?

- **Yes** would mean that no `Π¹₃` sentence true in `W_S` implies CH. Then
  `W_S`, the strongest test model found so far, is no counterexample.
- **No** would give a `Π¹₃` sentence true in `W_S` and false in
  `L^{S_{ω₂}}`. That sentence is the place to look for a counterexample:
  check whether it implies CH.

Plan for the yes direction. Take a `Σ¹₃` witness `x` in `L^{S_{ω₂}}`. It
lies in `L[G_β]` for some `β < ω₂`. Then:

1. If `β < ω₁`, it is already in `W_S`.
2. If `ω₁ ≤ β`, then `|β| = ℵ₁` in `L`. Take `M ≺ L_θ` of size `ℵ₁` with
   `ω₁ ⊆ M`, closed under `ω`-sequences, containing the name of `x`. The
   collapse sends the iteration to one of length `γ̄ < ω₂` computed in an
   `ω`-closed `L_θ̄`.
3. The missing lemma: a generic for that collapsed iteration, through any
   given condition, can be built inside `W_S` from `G_{ω₁}`. That needs a
   reindexing of a length-`γ̄` countable-support Sacks iteration into a
   length-`ω₁` one, below a condition. Groszek's and Kanovei's analyses of
   iterated perfect-set forcing are where such reindexings live. They are
   the next things to read.

The model of Kanovei and Lyubetsky, already flagged in PR #52
(`FREILING-DARTS-AS-NAMING.md` §8), is the second test model if `W_S` turns
out to be transferable.

## 7b. Third pass: what blocks Question 12

Written 2026-11-29, later still. Notation as in §7a. `S_ρ` is the
countable-support iteration of Sacks forcing of length `ρ`, computed in
`L`. `G_{ω₂}` is generic for `S_{ω₂}`, and `W_S = L[G_{ω₁}]`.

### Σ¹₃ truth is a covering statement

**Lemma 13** [paper]. Let `θ(x)` be `Π¹₂` and suppose `ω₁^L = ω₁`. There is a
sequence `⟨A_α : α < ω₁⟩ ∈ L` of analytic sets, coded in `L` and depending
only on `θ`, such that `θ(x) ⟺ x ∉ ⋃_α A_α` for every real `x`. So `∃x θ(x)`
holds exactly when the sets `A_α` fail to cover `ℝ`.

*Proof.* `¬θ` is `Σ¹₂`, so `¬θ(x) ⟺ x ∈ p[T]` for the Shoenfield tree
`T ∈ L` on `ω × ω₁` **[classical]**. A branch through `T_x` uses only
countably many ordinals. So `p[T] = ⋃_{α<ω₁} p[T↾α]`, and each `T↾α` is
countable in `L`, because `α < ω₁^L`. ∎

Both Sacks models have `ω₁ = ω₁^L`. So Question 12 becomes a covering
question. If an `L`-coded `ω₁`-sequence of analytic sets of Shoenfield type
covers the reals of `W_S`, must it cover the reals of `L^{S_{ω₂}}`?
Cardinal characteristics give no answer here. Every real of either model
lies in a closed null nowhere dense set coded in `L` (Sacks property). The
question is about which *particular* `L`-coded families cover.

### Everything below stage `ω₁` transfers

**Proposition 14** [paper, using R and Lemma H]. Let `σ` be `Π¹₃` with
`W_S ⊨ σ`. Then `L[r]^{S_ρ} ⊨ σ` for every real `r ∈ W_S` and every
countable `ρ`, with `S_ρ` computed in `L[r]`.

**Lemma H (homogeneity, to check).** Below a *determined* condition (one
whose trees depend continuously on the earlier generics), the countable
iteration `S_ρ` is isomorphic to all of `S_ρ`, by an isomorphism in the
ground model. For one Sacks real this is the homeomorphism `[T] ≅ 2^ω`.
For an iteration it composes these fibre by fibre, using a continuously
chosen family of homeomorphisms. I expect this to be routine but have not
written it out. Determined conditions are dense **[classical,
Baumgartner–Laver]**.

*Proof of Proposition 14.* Under R, `L[r] = L[G_ξ]` for some `ξ < ω₁`. The
segment of `G_{ω₁}` on `[ξ, ξ+ρ)` is `S_ρ^{L[G_ξ]}`-generic over `L[G_ξ]`.
Lemma H moves it through any determined condition. Theorem 8 then gives
`L[r] ⊨ 1 ⊩_{S_ρ} σ`. ∎

So a `Π¹₃` sentence true in `W_S` survives every *countable* stretch of
Sacks iteration over every `L[r]` in sight. All of those models satisfy
CH. A ¬CH model has to pass stage `ω₁`, and `W_S` holds no generic of length
`ω₁ + 1` over any `L[r]`. Under R its degrees have order type `ω₁`, while
such a generic would add a chain of type `ω₁ + 1`. So Theorem 8 cannot be
applied directly beyond `ω₁`, and stage `ω₁` is exactly where Question 12
lives.

### Reducing long iterations to countable ones

Let `x ∈ L^{S_{ω₂}}` with `θ(x)`, `θ` `Π¹₂`. By continuous reading of names
**[classical]**, there are a determined condition `q`, a countable set
`A ⊆ ω₂` and a continuous `f ∈ L` with `q ⊩ ẋ = f(⟨s_a : a ∈ A⟩)`.
Reindexing `A` by its order type `ρ < ω₁` turns `q` into a determined
condition `q' ∈ S_ρ`, because each tree of `q` depends only on coordinates
in `A`.

**Lemma G (the crux, open).** For a suitable choice of `A`, the sequence
`⟨s_a : a ∈ A⟩` is `S_ρ`-generic over `L` through `q'`.

**Proposition 15** [paper]. Lemmas G and H together, with R, give a positive
answer to Question 12. Then no `Π¹₃` sentence true in `W_S` implies CH.

*Proof.* Given `x` as above, Lemma G makes `L[⟨s_a⟩_{a∈A}]` an
`S_ρ`-extension of `L` in which `θ(x)` holds (`Π¹₂` down from
`L^{S_{ω₂}}`). So `L ⊨ ∃p ≤ q' (p ⊩_{S_ρ} θ(f(Ḣ)))`. By Lemma H, `W_S`
contains an `S_ρ`-generic `H` over `L` through `p`, namely a translate of
`G_ρ`. Then `θ(f(H))` holds in `L[H]` and so in `W_S`. So every `Σ¹₃`
sentence true in `L^{S_{ω₂}}` is true in `W_S`. ∎

**Why Lemma G is the real question.** `s_a` is Sacks-generic over all of
`L[G_a]`, which contains coordinates outside `A`. Lemma G needs `s_a` to be
generic for the *smaller* model's Sacks forcing,
`Sacks^{L[⟨s_b⟩_{b ∈ A∩a}]}`. In general a Sacks-generic real over `M` need
not be Sacks-generic over an inner model `N ⊆ M`. If `ω₁^N < ω₁^M`, then
`Sacks^N` is countable, so it is equivalent to Cohen forcing, and a
`Sacks^M`-generic adds no Cohen real. Here `ω₁^N = ω₁^M`, and the question
is whether maximal antichains of `Sacks^N` stay maximal in `Sacks^M`.

I checked one test case on paper. Let `T ∈ N[s]` be the perfect tree with
`[T] = {x : x_even = s}`. It has no perfect subset coded in `N`: the even
projection of such a subset would be an `N`-coded analytic singleton
`{s}`, which puts `s` in `N`. Yet every maximal antichain of `N` still
meets `T` in an uncountable set. That follows from a density argument,
using the perfect set property for analytic sets. So the first
obstruction one might expect, new perfect sets with no old perfect subset,
does not break maximality.

**Two outcomes.**

- If Lemma G holds for `A = N ∩ ω₂`, with `N` a countable elementary
  submodel, the answer to Question 12 is yes. Then no `Π¹₃` sentence true
  in `W_S` implies CH, and the next test model is the Kanovei–Lyubetsky one.
- If Lemma G fails, the failure gives an `L`-coded family of analytic
  sets, through Lemma 13, that covers the reals of `W_S` but not those of
  `L^{S_{ω₂}}`. That family is a `Π¹₃` sentence true in `W_S` and false in
  the `ω₂` model. It is the candidate counterexample to the conjecture,
  and the remaining check is whether it implies CH.

**Reading list for Lemma G.** Groszek, "Applications of iterated perfect
set forcing" (APAL 1988), for R and how sub-iterations behave. Kanovei's
papers on iterated perfect-set forcing over `L`. Ikegami, "Forcing
absoluteness and regularity properties" (APAL 2010), which I recall
characterises `Σ¹₃`-Sacks-absoluteness by Sacks-generics over each
`L[r]`. Proposition 14 shows that `W_S` has such generics under R, so
Ikegami's theorem, if I recall it right, would give
`W_S ≺_{Σ¹₃} L^{S_{ω₁+1}}`. That is one Sacks step past `W_S`, and the
first test of Lemma G.

## 7c. Fourth pass: the literature settles Question 12

Written 2026-11-29. I had two sources read for this pass (by fetching the
papers; the quotes below were checked in the text):

- J. Schilhan, "`Σ¹₃` sets in the Sacks model", arXiv 2506.15308 (dated
  July 11, 2025);
- D. Ikegami, "Forcing absoluteness and regularity properties", ILLC
  preprint PP-2009-25 (2009), later APAL.

**What they say** **[checked]**:

- *Degrees* (Schilhan Fact 2.4, credited to Groszek and A. Miller). Over
  `V`, in a countable-support Sacks iteration `s̄` of length `λ`, the
  `V`-degrees of reals are exactly `[s̄↾C_α]` for `α ≤ λ` not a limit of
  uncountable cofinality. Here `C_α` is a countable cofinal subset of `α`
  at limits, and `{α}` otherwise. They form a well-order of type `λ` when
  `λ` is a limit of uncountable cofinality.
- *Stage `ω₁` reflects everything* (Schilhan Cor. 3.5). "`Σ¹₃` formulas
  are absolute between `V[s̄↾ω₁]` and `V[s̄]`", for any length. Cor. 3.8
  gives the same for `Σ¹₄` when `cf(λ) > ω`. As a side note, Cor. 3.8 is
  stated for any `λ`, but its proof uses Thm 3.7, which needs `cf(λ) > ω`.
  We only use `λ = ω₂`.
- *One Sacks step* (Ikegami Thm 1.2, with Brendle–Löwe). `Σ¹₃`-absoluteness
  between `V` and its Sacks extensions holds iff every `Σ¹₂` set contains
  or misses a perfect set, iff for every real `x` some real is not in
  `L[x]`. So my "recalled" form in §7 item 2 was right. The `§7b` version
  ("a Sacks-generic over each `L[r]`") was wrong, and Ikegami says so: the
  genericity condition already fails for Sacks.

**Consequences.**

1. **Question 12: yes** [checked]. Take `V = L` and `λ = ω₂`. Then `W_S`
   and `L^{S_{ω₂}}` agree on `Σ¹₄` sentences, so on `Π¹₃` and `Π¹₄` ones.
   No `Π¹₄` sentence true in `W_S` implies CH. `W_S` is not a
   counterexample to the conjecture.
2. **Proposition 11 is now unconditional** [paper + checked]. For
   `λ = ω₁`, the degrees form a chain of type `ω₁`, and every real lies
   below some `[s̄↾C_α]` with `α` countable. So `σ_lin` and `σ_ctbl` hold
   in `W_S`, and `σ_count` (`Π¹₅`) implies CH there. With consequence 1,
   **`Π¹₅` is the exact threshold for `W_S`**. This also explains why I
   could not find a `Π¹₄` form of `σ_ctbl` (§7a): there is none.
3. **§7b is superseded for `W_S`.** Lemmas G and H are no longer needed
   for this model. Lemma 13 and Proposition 14 stand, and R should be
   read in the corrected form above (`L[r] = L[s̄↾C_α]`, not `L[G_ξ]`).

### The conjecture reduced to one preservation lemma

**Lemma G′ (open).** Suppose `W ⊨ ∀r (ℝ ⊄ L[r])`. Then `W` and `W[s̄↾ω₁]`
agree on `Σ¹₃` sentences, where `s̄` is a countable-support Sacks iteration
over `W`.

**Theorem 16** [paper, from the checked results]. Lemma G′ implies the
conjecture. If `σ` is `Π¹₃` and ZFC + `σ` ⊢ CH, then ZFC + `σ` ⊢
`∃r (ℝ ⊆ L[r])`.

*Proof.* Let `W ⊨ σ + ∀r (ℝ ⊄ L[r])`. Since `W ⊨ CH` (by the hypothesis on
`σ`), the length-`ω₂` iteration over `W` gives `W[s̄] ⊨ ¬CH`. By Lemma G′,
`σ` holds in `W[s̄↾ω₁]`. By Schilhan Cor. 3.5 over `V = W`, it holds in
`W[s̄]`. So ZFC + `σ` + ¬CH is consistent, which is a contradiction. ∎

**Attack on Lemma G′.** Induct along `β ≤ ω₁`, with
`W_β = W[s̄↾β]`, and show `W ≡_{Σ¹₃} W_β`. There are two steps.

- **Successor.** `W_{β+1}` is a single Sacks extension of `W_β`. Ikegami's
  Theorem 1.2 gives `W_β ≡_{Σ¹₃} W_{β+1}`, *provided* `W_β` still satisfies
  `∀r ∃y (y ∉ L[r])`. So the first sub-lemma is: **(a)** a countable
  Sacks iteration over a universe in which no real constructs all reals
  does not add a real that constructs all reals. (For `W = L` this fails
  trivially: `L` has `ℝ ⊆ L[0]`. That is why the hypothesis is needed.)
  A natural route goes through Schilhan Lemma 2.9: every new real `x` of
  `W[s]` is Sacks over `W` with `W[x] = W[s]`. So if `ℝ^{W[s]} ⊆ L[x]`,
  then `L[x]` contains every real of `W` as well as a Sacks-generic over
  `W`. The question is whether a Sacks-generic real can construct all
  `ℵ₁` reals of its ground model.
- **Limit `β` of countable cofinality.** New reals appear at the limit.
  Schilhan Prop. 5.3 (a sequence whose initial segments are all generic is
  generic) and his Thm 3.4 proof technique are the tools. The sub-lemma is
  **(b)**: a `Σ¹₃` statement true in `W_β` with `β` limit already holds in
  some `W_γ`, `γ < β`.

Limits of uncountable cofinality add no reals. So (a) and (b) give
Lemma G′, and with it the conjecture.

**On (a).** If `ℝ^{W[s]} ⊆ L[x]`, then ground reals are coded into a
Sacks-generic. Sacks forcing has size `2^{ℵ₀} = ℵ₁` in `W`, so a generic
can in principle code `ℵ₁` ground reals. Whether a *generic* filter must
avoid coding them is a density question: is there, below every perfect
tree, a perfect subtree forcing some ground real `y ∉ L[ṡ]`? I expect yes,
by fusion, choosing `y` to diagonalise against the countably many
`L`-definitions available at each fusion level. That proof is the next
thing to write.

## 7d. Fifth pass: sub-lemma (a) is false; a better route to Lemma G′

Written 2026-11-29.

### (a) fails, and `W_S` is the counterexample

**Proposition 17** [checked + paper]. `W_S ⊨ ∀r (ℝ ⊄ L[r])`, but a Sacks real
`s` over `W_S` constructs every real of `W_S[s]`.

*Proof.* `W_S[s] = L^{S_{ω₁+1}}`. By Schilhan Fact 2.4 with `λ = ω₁+1`, the
degrees of reals there form a well-order of type `ω₁ + 2` with top degree
`[s]`. Schilhan's remark after Cor. 3.5 says the same in so many words: for
`λ = ω₁+1` "there is a maximal L-degree". So `ℝ ⊆ L[s]`. ∎

So the induction planned in §7c breaks at the first successor past `W_S`.
`W_S[s]` no longer satisfies Ikegami's hypothesis, and Ikegami's theorem
says nothing about the next step. Lemma G′ itself is not refuted, since
for `W = W_S` it holds by Schilhan Cor. 3.5 (`λ = ω₁·2`). The induction
was simply the wrong proof.

A side remark worth keeping. `W_S` and `W_S[s]` have the same `Π¹₃`
theory, by Schilhan Cor. 3.5 again. But `W_S[s] ⊨ ∃r (ℝ ⊆ L[r])` and `W_S`
does not. So the `Σ¹₄` sentence `∃r (ℝ ⊆ L[r])` is not decided by the `Π¹₃`
theory. That is consistent with the conjecture, which only concerns `Π¹₃`
sentences that imply CH, but it shows the conjecture cannot be proved by
pinning down the whole `Π¹₃` theory.

### Lemma G′ through Ikegami's general theorem

Ikegami's main theorem (Thm 4.1 **[checked]**) is not only about Sacks
forcing. For any strongly arboreal proper forcing `P`, `Σ¹₃`-`P`-absoluteness
is equivalent to `P`-measurability of all `Σ¹₂` sets. His Thm 1.3, read only
in the introduction, adds a third equivalent: for every real `a` and every
condition `T`, there is a quasi-`P`-generic real in `[T]` over `L[a]`. Apply
this to `P = S_α`, the countable-support Sacks iteration of a fixed
*countable* length `α`. Then Lemma G′ reduces to two claims.

- **(i)** `S_α`, for countable `α`, is strongly arboreal and proper in
  Ikegami's sense, with conditions given by iterated perfect trees, and the
  three-way equivalence holds for it. Properness is classical. The
  "arboreal" form needs the Baumgartner–Laver representation by determined
  conditions.
- **(ii)** *Quasi-genericity for iterations.* A sequence `⟨x_i : i < α⟩` is
  quasi-`S_α`-generic over `L[a]` if `x_i ∉ L[a, ⟨x_j⟩_{j<i}]` for every
  `i`. For `α = 1` this is Ikegami's Example 2.16(4) **[checked]**, where
  quasi-Sacks-generic over `M` means not in `M`. What has to be proved is a
  Mansfield–Solovay theorem for iterated perfect sets: a Borel set coded in
  `L[a]` that contains such a sequence contains an iterated perfect set.

**Theorem 18** [paper, conditional on (i) and (ii)]. If `W ⊨ ∀r (ℝ ⊄ L[r])`,
then Lemma G′ holds for `W`. With Theorem 16, the conjecture follows.

*Proof.* Fix a countable `α`, a real `a` and a condition `T` of `S_α`. Build
`x_i ∈ W` by recursion on `i < α`. At step `i`, the hypothesis applied to
`r = a ⊕ t ⊕ ⟨x_j⟩_{j<i}` gives a real outside `L[r]`. Moving it into the
fibre of `T` above `⟨x_j⟩_{j<i}`, by the continuous homeomorphism with
`2^ω` in `L[r]` (Lemma H), keeps it outside `L[r]`. This is a countable
recursion, so it stays in `W`. By (ii) the sequence is quasi-generic in
`[T]`, so by (i) Ikegami's theorem gives `Σ¹₃`-`S_α`-absoluteness in `W`
for every countable `α`. Every real of `W[s̄↾ω₁]` appears at a countable
stage, and `Π¹₂` facts pass up from `W[s̄↾α]` (Shoenfield). So `W` and
`W[s̄↾ω₁]` agree on `Σ¹₃` sentences. ∎

**Sanity check against `W_S`.** Theorem 18 predicts Lemma G′ for `W_S`. That
is true, by Schilhan Cor. 3.5. It does *not* predict anything for
`W_S[s]`, where the hypothesis fails (Proposition 17). So there is no
conflict.

**Next.**

1. Read Ikegami §4 in full (the fetch only reached Claim 4.2). Check the
   exact definition of "strongly arboreal" and whether it admits
   iterations. If it does not, prove the `Σ¹₃`-absoluteness direction
   directly for `S_α` by the same proof, which needs only properness,
   continuous reading of names and the measurability dichotomy.
2. Prove (ii), the Mansfield–Solovay step for iterated perfect sets, by
   induction on `α`. The one-coordinate case is the classical theorem. The
   inductive step needs the fibre-wise version, uniformly in a parameter,
   and that is where Lemma H's continuous choice of homeomorphisms enters.

## 7e. Sixth pass: claim (i) read against Ikegami §4

Written 2026-11-29. The whole of Ikegami PP-2009-25 has now been read (by
fetching it). **[checked]**:

- *Arboreal* means the conditions are perfect trees on `ω` or `2`, ordered
  by inclusion. *Strongly arboreal* adds closure under restriction to a
  node, `T_t ∈ P`. All the forcings in the paper add a single real. The
  paper never mentions iterations or products.
- **Thm 4.1.** If `P` is strongly arboreal and proper, then
  `Σ¹₃`-`P`-absoluteness holds iff every `Σ¹₂` set is `P`-measurable. There
  is no other hypothesis.
- **Thm 4.3.** This adds the quasi-generic form, under the standing
  assumption (*) that the codes of Borel sets in the ideal `I*_P` form a
  `Σ¹₂` set. Prop 2.17(1) derives (*) for strongly arboreal, strongly
  proper, provably `Σ¹₂` forcings. But Question 7.2 asks whether (*) can be
  proved under those same hypotheses. I can't reconcile the two from the
  text, so I won't rely on (*).

**What this does to claim (i).** `S_α` with `α` countable is not arboreal as
it stands. Its conditions are iterated perfect sets in `(2^ω)^α`. Coding
`(2^ω)^α` as `2^ω` by a fixed homeomorphism turns each condition into a
perfect tree. Restricting to a node fixes finitely many finite initial
segments at finitely many coordinates, and that is still an iterated
perfect set. So I expect the coded `S_α` to be strongly arboreal
**[paper, not written out]**. It is proper. Then Thm 4.1 applies with no
need for (*), and Theorem 18 needs only:

- **(ii′)** In a universe where no real constructs all reals, every `Σ¹₂`
  subset of `(2^ω)^α` is `S_α`-measurable, for every countable `α`.

That is the iterated form of Brendle–Löwe's theorem. It replaces (ii), the
quasi-generic form, and avoids the unclear assumption (*).

**Where (ii′) gets hard.** Take `α = 2`, a `Σ¹₂` set `A ⊆ 2^ω × 2^ω` and a
condition `(T₀, Ṫ₁)`. For each `x₀ ∈ [T₀]`, Brendle–Löwe relativised to
`x₀` gives a perfect subtree of `Ṫ₁(x₀)` that lies inside the section
`A_{x₀}` or misses it. Two things are needed:

1. *Uniformity.* The subtree has to be chosen continuously in `x₀` on some
   perfect `T₀′ ≤ T₀`.
2. *A complexity jump.* The set of `x₀` whose section contains a perfect
   set has the form `∃T ∀y ∈ [T] (Σ¹₂)`, which is `Σ¹₃`, not `Σ¹₂`. So the
   one-dimensional theorem cannot be applied to it.

Either problem could be where the conjecture fails. If `S_2`-measurability
of `Σ¹₂` sets fails in some universe where no real constructs all reals,
Ikegami's Thm 4.1 gives a `Σ¹₃` statement that changes after two Sacks
steps, and that is the candidate counterexample.

**Next attack.** Prove (ii′) for `α = 2` by fusion. Build `T₀′ ≤ T₀` level
by level. At each splitting node, apply the relativised one-dimensional
theorem with the parameter set to the *finite* tree built so far plus the
node, so that only `Σ¹₂` instances are ever used. Then glue the resulting
subtrees continuously. The point to check is that countably many
applications, each relative to a real, can be dovetailed into one fusion
sequence. This is how Ikegami's own Thm 4.1 is proved for one coordinate,
and it is where the `α = 2` case will succeed or fail. A second line, in
parallel, is to check whether Schilhan's proof of his Thm 3.4 reflects
`Σ¹₃` witnesses below stage `ω₁` when the ground model has no real
constructing all reals. If it does, (ii′) is not needed at all.

## 7f. Seventh pass: inside Schilhan's proof

Written 2026-11-29. Schilhan §2–3 has now been read in detail (by fetching
the paper). The proofs below are summarised **[checked]**, and my own
additions are marked **[paper]**.

**How Theorem 3.4 works.**

- The witness is `f(s̄↾C)`, with `C` countable and `f` continuous. This is
  continuous reading of names (Fact 2.6), with conditions represented as
  closed sets `X ⊆ (2^ω)^C` whose fibres are perfect (Def 2.5).
- Lemma 3.3 is the engine. Take a `Π¹₂` statement about `f(s̄↾C)`, forced by
  `(X, C)`. Moving `C` to any other set `D` of the same order type, by the
  order isomorphism, keeps it forced. So `Π¹₂` facts about such a witness
  depend only on the *order type* of its support.
- The support is moved onto the initial segment `α = otp(C) < ω₁`. Then
  Shoenfield absoluteness lifts the statement to `S^{*ω₁}`, and homogeneity
  of `S^{*ω₁}` moves it to the trivial condition. Homogeneity is asserted
  in the paper without proof. The following argument supplies it (J4
  item 5b).
- Nothing about the ground model beyond ZFC is used. So Theorem 3.4 and
  Cor 3.5 hold over our `W`. That was already used in Theorem 16.

**Cone homogeneity (J4 5b, paper proof, 2026-12-15).** For any ordinal
λ let P_λ be the countable-support iteration of Sacks forcing, using
all perfect trees in each intermediate extension. For p ∈ P_λ the
whole order is isomorphic to the cone below p after identifying
mutually extending conditions. In particular any sentence with check
parameters forced somewhere is forced by the top.

*Presentation.* Use the ordinary iteration order, with missing entries
equal to the full tree 1. At a successor a condition is a prefix r
and a tree name τ valid under r. Below the same prefix identify names
forced equal by r. More generally (s, υ) extends (r, τ) exactly when
s ≤ r and s forces υ ⊆ τ. At limits take the coordinatewise iteration
test at every earlier stage. Quotienting by mutual extension therefore
identifies precisely equivalent prefixes with locally equal entries.
One can use names for subsets of the countable set of finite binary
strings, given by antichains deciding membership, so all choices of
representatives can be made from sets. A name needed only below r
can be made total by mixing it with 1 on a maximal antichain
completing {r}. Neither operation changes its value below r.

*One coordinate.* For a perfect tree T, follow the successive splitting
choices in T to obtain the canonical homeomorphism h_T from Cantor
space onto [T]. Send U to the tree H_T(U) of initial segments of
the image of [U] under h_T. This compact perfect image determines a perfect subtree
of T. Taking inverse images of branch sets gives the inverse on all
perfect subtrees of T. Both maps preserve inclusion, H_T(1) = T and
H_1 is the identity. These definitions work uniformly inside each
intermediate extension.

*Recursion.* Write p_α = p↾α. Build order isomorphisms j_α from P_α
onto P_α↓p_α commuting with restriction. Start with the trivial map.
At stage α translate a name τ by replacing every pair (ρ, s) in it
with (j_α⁎ρ, j_α(s)), recursively in rank. Here names are over the
quotient orders, obtained from raw names by sending each condition
to its class. The target names are over the cone. For a generic G
on the source the translated value at j_α[G] equals the original
value at G by rank induction. In particular check parameters are
fixed in value. A cone generic generates a full generic by upward
closure, recovered on the cone by intersection. To read a full name
on the cone, recursively replace each condition s by all common
extensions of s and p_α, retaining the recursively restricted
subname at each. This gives the same value since the full generic
contains p_α and is directed. Cone names also serve as full names
below p_α. Thus forcing below corresponding prefixes agrees, with
the reverse translation given by the inverse isomorphism on names.

Let T be p(α) read on that cone. Put

    j_{α+1}(r, τ) = (j_α(r), H_T(j_α⁎τ)),

where the displayed operation on names is evaluated in the extension.
Concretely, take the nice name {(σ̌, u) : u ≤ j_α(r), u ⊩ σ ∈ H_T(j_α⁎τ)}
and mix it with 1 off j_α(r). Only its value below j_α(r) is used.
For an input (s, υ) below p_{α+1}, read υ on the cone, take
H_T⁻¹(υ) under s, and translate back by j_α⁻¹ on names over the
prefix j_α⁻¹(s). This is defined because s forces υ ⊆ T. The two
composites give forced equality under the relevant prefixes.
For s ≤ r the test for inclusion of two source trees under s
is equivalent to inclusion of their images under j_α(s), since
both use the same T there. This proves order preservation and
reflection, independence of representatives and coherence.

*Limit δ.* For q ∈ P_δ use the compatible classes j_α(q↾α) for
α < δ. To realise them by one condition, recursively keep the prefix
already built and append the last name of a representative of
j_{α+1}(q↾(α+1)). Its own prefix is equivalent to the one built,
so the name is valid there. At intermediate limits the earlier
restrictions determine the class by the iteration order. Outside
supp(q) ∪ supp(p) both trees are 1, so always use the literal
missing entry there. Thus at every limit the assembled support is
countable, even for δ of uncountable cofinality. It lies below p_δ
by restriction. Conversely for u ≤ p_δ the inverse prefix classes
are coherent by bijectivity and restriction of the forward maps.
The same assembly works outside supp(u) ∪ supp(p) with inverse
identity there. These constructions are inverse and preserve order
because all successor restrictions do. This proves the recursion.

*Application.* If p forces a sentence with ground parameters, the
top of its cone forces it. Translation along j_λ gives the same
sentence at the full top. In Schilhan's Theorem 3.4 take λ = ω₁
and express newness as nonmembership in the check name for the
ground set of reals. The formula and its ground parameters are fixed.
No distinguished generic name has to be fixed. This supplies the
homogeneity step used for Corollary 3.5.

*Link to Schilhan's presentation.* The proof is written for the
countable-support iteration with names. Schilhan's conditions are
closed sets with perfect fibres (Def 2.5). Fact 2.6 represents the
iteration by them. If S^{*ω₁} is the countable-support iteration itself,
each such condition is a condition of P_{ω₁}, or is equivalent to one,
and the argument applies directly. If it is instead a separate poset
that embeds densely into P_{ω₁} by some e, then for a sentence Φ with
check parameters, x ⊩ Φ holds iff e(x) ⊩ Φ, and e(1) = 1. So the
conclusion transfers either way. The definition number that fixes
which case holds should be added when the paper is reread. ∎

[Review and scope](reviews/reports/J4-5b-second-review.md). [Independent AI referee](reviews/reports/J4-5b-independent-referee.md)
(Claude, 2026-12-15): 0 FAILS. Its two wording FIXes are applied above.

**Flags in the paper** [checked, my reading]:

1. Cor 3.8 (`Σ¹₄`) is stated for every `λ`, but its proof needs
   `cf(λ) > ω`. The paper's own example refutes it at `λ = ω₁+1`: "there is
   a maximal degree" is `Σ¹₄`, true at `λ = ω₁+1`, false at `ω₁`. Our use is
   at `λ = ω₂`, where it is fine.
2. The proof of Cor 3.5 produces *a* new witness, not the given real. It
   is repaired by applying Theorem 3.4 to `φ(x)` with a dummy variable.
3. Lemma 2.7's `Σ¹₂` "moreover" clause is not proved in the text.
   Theorem 3.4 uses only the `Σ¹₁` and `Π¹₁` cases.

**Why this does not reach `W` itself.** Theorem 3.4 reflects into stage
`ω₁`, not below it, because it needs a single homogeneous forcing that
contains every countable order type. Reflecting a witness into `W` needs
`W` to contain a point of the closed set `ι[X]` that avoids a `Σ¹₂` set.
This is exactly `S_α`-measurability, (ii′) of §7e. So Schilhan's method
leads back to (ii′); it does not bypass it.

**Proposition 19 (a case split)** [paper]. Let `W_β = W[s̄↾β]`. Suppose
that at some stage `β₀ < ω₁`, `W_{β₀} ⊨ ℝ ⊆ L[x]` for a real `x`. Then
from `β₀` on, the iteration is, as far as reals go, the Sacks iteration
over `L[x]`. That is, `W_γ` and `L[x][s̄↾[β₀, γ)]` have the same reals for
every `γ ≥ β₀`.

*Proof.* Sacks conditions are reals, so `W_{β₀}` and `L[x]` have the same
Sacks forcing. Every dense set in `L[x]` is dense there, so the next Sacks
real over `W_{β₀}` is Sacks over `L[x]`. By continuous reading (Fact 2.6),
each new real is `f(s̄↾C)` with `f` coded by a real of `W_{β₀}`, which lies
in `L[x]`. Repeat this along the iteration. Limits are handled by Fact
2.6's characterisation of genericity. ∎

So Lemma G′ splits into two cases.

- **(A) The hypothesis survives every countable stage.** Every `W_β`,
  `β < ω₁`, has no real constructing all reals. Successor steps are then
  Ikegami's theorem. What remains is the limit sub-lemma (b) of §7c.
- **(B) The hypothesis first fails at a stage `β₀`.** By Proposition 19
  the tail is a Sacks iteration over `L[x]`. Schilhan over `V = L[x]` then
  compares `W_{β₀}` with the rest. What remains is to compare `W` with
  `W_{β₀}`, which takes fewer than `β₀` steps of case (A). There is one
  more subtlety: `W_{β₀} ⊨ ∃r (ℝ ⊆ L[r])` while `W` does not, but as
  Proposition 17 shows, that sentence is `Σ¹₄` and need not matter.

`W_S` is case (B) with `β₀ = 1`. Its tail is the Sacks iteration over
`L[s₀]` and, after re-indexing, over `L` itself. That is why Schilhan's
theorem over `L` settled it.

**Next.**

1. *Case (B) never needs (b):* if `β₀` is a successor, then everything
   before it is successor steps from `W`, plus earlier limits. Test whether
   `β₀` can be a limit.
2. *Decide whether case (B) can occur for a universe that is not itself a
   Sacks model.* Can a Sacks real over `W` construct all reals of `W` when
   `W` is, for example, `L` with `ℵ₁` Cohen reals? If such a real never
   exists outside Sacks-type models, case (A) is the general case and
   everything comes down to the limit sub-lemma (b).
3. Prove (b) with Schilhan's own tools: Fact 2.6, Lemma 3.3 re-indexing,
   and Prop 5.3 (if every initial segment of a sequence is generic, so is
   the sequence).

## 7g. Eighth pass: when does one Sacks real construct all ground reals?

Written 2026-11-29. This is case (B) at stage `β₀ = 1`. Let `s` be Sacks over
`W`, where `W ⊨ ∀r (ℝ ⊄ L[r])`.

**Lemma 20 (dichotomy)** [paper]. For a condition `T` and a real `y ∈ W`, let
`Q_y^T = {x ∈ [T] : y ∈ L[x]}`, a `Σ¹₂(y, t)` set. Exactly one of these
holds:

1. below every `T′ ≤ T` there is `T″ ≤ T′` with `[T″] ⊆ Q_y^T`, and then
   `T ⊩ y ∈ L[ṡ]`;
2. some `T′ ≤ T` has `[T′] ∩ Q_y^T = ∅`, and then `T′ ⊩ y ∉ L[ṡ]`.

So `T ⊩ ℝ^W ⊆ L[ṡ]` iff alternative 1 holds for every `y ∈ ℝ^W`.

*Proof.* `W` satisfies the hypothesis of Brendle–Löwe, so every `Σ¹₂` set
is Sacks-measurable in `W` (Ikegami Prop 2.10 **[checked]**). That is, below
every condition the set either contains or misses a perfect set. In
alternative 2, "`∀x ∈ [T′] (y ∉ L[x])`" is `Π¹₂` and so passes up to
`W[s]`. In alternative 1, the conditions `T″` with all branches in
`Q_y^T` are dense below `T`, so the generic passes through one of them.
Each branch then constructs `y`, in particular `s`. ∎

**Proposition 21 (a counting limit)** [paper]. If `W ⊨ ¬CH`, then no Sacks
real over `W` constructs all reals of `W`. The reason is that `L[s]` has
only `ℵ₁` reals and Sacks forcing preserves `ω₁`. So case (B) can only
happen over CH universes. That fits, since the conjecture only concerns
those.

**A wrong turn, recorded so it is not repeated.** I first tried to show
alternative 1 always holds, using "every perfect tree has a perfect
subtree each of whose paths *computes* it". That gives, for every
`y ∈ V`, a dense set of conditions all of whose paths compute `y`. So a
Sacks real would compute every ground real, which is impossible, since it
computes only countably many. So that Turing form of the "pointed
subtree" lemma is false as I stated it. The constructibility form (paths
*construct* the subtree) is not refuted by this count when CH holds, but
I have no proof of it either.

**Question 22.** Let `W_C = L[⟨c_ξ : ξ < ω₁⟩]` (`ℵ₁` Cohen reals). Does
some Sacks condition force `ℝ^{W_C} ⊆ L[ṡ]`? By Lemma 20 this asks, for
each `T ∈ W_C`, whether some `c_ξ` admits `T′ ≤ T` none of whose branches
constructs it.

- If `T ∈ L[⟨c_ξ⟩_{ξ ∈ A}]` with `A` countable, the natural candidate is
  `ξ ∉ A`.
- The obstacle is that every perfect `T′` in `W_C` contains branches of the
  form `h_{T′}^{-1}(c_ξ ⊕ z)`. Whether such a branch constructs `c_ξ`
  depends on whether it constructs `t′`, which is the constructibility
  form of the pointed-subtree question.
- A homogeneity argument for `Add(ω, ω₁)` over `L` that fixes the support
  of `T` while moving `c_ξ` is the obvious tool. It does not yet give a
  contradiction, because `T′` may have `ξ` in its own support.

**What the answer would do.**

- *Yes for every CH universe* (case (B) always happens at stage 1):
  sub-lemma (a) fails everywhere, as `W_S` already showed it can. Lemma G′
  becomes a lightface comparison between `W` and `L[s₀]^{S_{ω₁}}`, by
  Proposition 19 and Ikegami. Parameters from `W` are not in `L[s₀]`
  automatically, so this is genuinely lightface.
- *No for `W_C`*: then `W_C` is a case (A) universe, and the limit
  sub-lemma (b) is the only thing left to check for it.

## 7h. Ninth pass: the conjecture as a conservativity statement

Written 2026-11-29 (morning).

### Question 22 does not bear on the conjecture

`W_C = L[⟨c_ξ : ξ < ω₁⟩]` has a Cohen real over every `L[r]`. Each `r` lies
in `L[⟨c_ξ⟩_{ξ∈A}]` for a countable `A`, and any `c_η` with `η ∉ A` is Cohen
over that model. So by Corollary 9 no `Π¹₃` sentence true in `W_C` implies
CH, whatever the answer to Question 22. Question 22 is still a fair
question about Sacks reals, but it is off the conjecture's path. The
universes that matter are those Corollary 9 leaves open:

- no Cohen, random or Sacks-product generic over any `L[r]`;
- `ω₁^{L[r]} = ω₁` for every `r`;
- no real constructs all reals.

### The clean form

**Theorem 23** [paper]. The conjecture is equivalent to:

> ZFC + ¬CH and ZFC + `∀r (ℝ ⊄ L[r])` prove the same `Σ¹₃` sentences.

*Proof.* ¬CH implies `∀r (ℝ ⊄ L[r])`, because each `L[r]` has only `ℵ₁`
reals. So every `Σ¹₃` consequence of the second theory is one of the
first. The conjecture says: if `σ` is `Π¹₃` and ZFC + `σ` ⊢ CH, then
ZFC + `σ` ⊢ `∃r (ℝ ⊆ L[r])`. Its contrapositive is: if ZFC + `σ` +
`∀r (ℝ ⊄ L[r])` is consistent, so is ZFC + `σ` + ¬CH. Put `φ = ¬σ`. This
says that every `Σ¹₃` sentence `φ` provable from ZFC + ¬CH is provable from
ZFC + `∀r (ℝ ⊄ L[r])`. ∎

So the conjecture says that, as far as `Σ¹₃` sentences can tell, the
failure of CH is nothing more than "no single real constructs all reals".
That is a compression statement in exactly the sense of this note: the
only `Σ¹₃` trace of having many reals is the failure of level-1
compression relative to every real.

**The local form** [classical facts + paper]. For `θ` in `Π¹₂`, `θ(x)` holds
iff `L[x] ⊨ θ(x)`, by Shoenfield. Equivalently, `(L_{ω₁}[x], x)`
satisfies a `Π₁` property. So a `Σ¹₃` sentence `∃x θ(x)` says that some real
`x` has a certain *local type*: a `Π₁` property of its own constructible
universe. Theorem 23 then reads as follows. A local type that every ¬CH
universe must realise is already realised in every universe where no
real constructs all reals.

**Known `Σ¹₃` consequences of `∀r (ℝ ⊄ L[r])`** [checked]. `Σ¹₃`-Sacks
absoluteness and Sacks-measurability of `Σ¹₂` sets (Ikegami Thm 1.2,
Brendle–Löwe). By Schilhan, the ω₂-Sacks model and `W_S` are
`Σ¹₄`-equivalent. So every `Σ¹₃` consequence of ¬CH holds in `W_S`, and no
gap between the two theories can be seen from Sacks models.

### Where a counterexample would have to live

Schilhan's reflection theorem uses three ingredients: continuous reading
of names, invariance of `Π¹₂` forcing facts under order-preserving
re-indexing of supports (his Lemma 3.3), and homogeneity of the
`ω₁`-iteration. All three should hold for countable-support iterations of
the other standard tree forcings with no Cohen or random reals (Silver,
Miller, Laver, Mathias). So I expect **[expected]** the `ω₁`- and
`ω₂`-iterations of each of these to be `Σ¹₃`-equivalent as well, which
would rule them out as counterexamples.

Homogeneity is what fails for **Jensen-type forcings**. Jensen's forcing
is rigid (§2a of the records note). Kanovei and Lyubetsky's products and
iterations of it produce universes with a `Π¹₂` set of generic reals, and
no Cohen or random reals over `L`. In such a universe a real's local type
can say "I am one of the generics", which is a `Π¹₂` statement. That is
exactly the kind of local information a ¬CH extension might be unable to
reproduce.

**Next attack.**

1. Take `W_J`, the `ω₁`-length finite-support product of Jensen forcing
   over `L` (Kanovei–Lyubetsky). List the `Π¹₃` sentences it satisfies
   that involve the `Π¹₂` set `G` of generics. The first candidate is
   "every real is constructible from finitely many members of `G`". That
   is `Π¹₄` as written, and the task is to see whether a `Π¹₃` variant
   still implies CH.
2. Check whether `W_J` meets the remaining-case conditions above: no
   Cohen or random reals over any `L[r]`. Jensen generics are
   `ω^ω`-bounding and add no Cohen reals over `L`, but this has to be
   checked relative to each `L[r]`.
3. If `W_J` satisfies a `Π¹₃` sentence implying CH, then by Theorem 23 the
   conjecture fails, and the counterexample is a statement about Jensen
   generics. If not, the conjecture survives its hardest natural test.

## 7i. Tenth pass: Jensen products are not counterexamples

Written 2026-11-29. I had the Kanovei–Lyubetsky papers read by fetching
them: arXiv 1408.3901 (revised 2018) and arXiv 1702.03566. **[checked]**:

- 1408.3901 uses the *finite-support product of countably many* copies of
  Jensen's forcing over `L`. Thm 1.1: in the extension, "the set of
  ℙ-generic reals is non-empty, countable, and Π¹₂, but it has no OD
  elements."
- 1702.03566 uses a *finite-support product of `ω₁ × ω`* Jensen-type
  forcings defined in `L`. Thm 1.1: in `L[X]` there is no lightface
  analytically definable well-ordering of the reals.

**Proposition 24** [paper, from classical facts]. Neither model is a
counterexample.

1. *Countable product.* The generic sequence `⟨x_n⟩_{n<ω}` is a single real
   `r`, and every real of the extension is in `L[r]`. So `∃r (ℝ ⊆ L[r])`
   holds, which is the conjecture's conclusion.
2. *Any finite-support product of infinitely many nontrivial forcings*
   adds a Cohen real over the ground model **[classical]**. In a ccc
   finite-support product over `L`, each real `r` depends on countably many
   coordinates `A`. The factors outside `A` form a finite-support product of
   infinitely many nontrivial forcings, generic over `L[G↾A] ⊇ L[r]`. So
   there is a Cohen real over `L[r]`, and Corollary 9 rules the model out.
   This covers 1702.03566's `L[X]`, and the `ω₁`-product that §7h proposed
   to test.

So *finite support always brings Cohen reals back in*, and with them
Corollary 9. A counterexample needs a rigid forcing *and* countable support
(or no products at all). That is the setting of Kanovei's "On
nonwellfounded iterated Sacks extensions" (arXiv math/9508206, the paper
that gives Lemma H), and of countable-support iterations of Jensen-type
forcings.

**Next attack.** Let `W_{J*}` be the countable-support iteration of length
`ω₁` over `L` in which stage `α` adds a Jensen-type real over `L[G_α]`. The
forcing is built in `L[G_α]` from `◇`, so the whole iteration is definable
in `L`. Then:

1. Check the remaining-case conditions. There should be no Cohen or random
   reals over any `L[r]`, because Jensen forcing is a subforcing of Sacks
   with the Sacks property and that property passes through
   countable-support iterations **[expected]**. And no real should
   construct all reals.
2. Look for a `Π¹₃` sentence that uses definability of the generics. The
   real `x_α` added at stage `α` should be a `Π¹₂` singleton relative to
   `⟨x_β⟩_{β<α}`, the iterated form of Jensen's theorem. A `Π¹₃` sentence
   can then say: "for every real `y`, `L[y]` satisfies the `Σ₁` statement
   that `y` is constructible from an initial segment of such a definable
   chain."
3. The question is whether a ¬CH universe can contain only reals whose
   local type is "inside such a chain". If the chain must have countable
   length in each `L[y]`, while ¬CH needs `ℵ₂` reals, that is the shape of
   a counterexample.

## 7j. Eleventh pass: the Jensen iteration

Written 2026-11-29. `W_{J*}` is the countable-support iteration of length
`ω₁` over `L`. At stage `α` it adds a real `a_α` generic over `L[G_α]` for
Jensen's forcing `J^{L[G_α]}`, which is built in `L[G_α]` by Jensen's `◇`
construction. That construction is uniform in a real coding `G_α`. Write
`Gen(a, w)` for "`a` is `J^{L[w]}`-generic over `L[w]`". It is `Π¹₂` in
`(a, w)`: meeting every dense set that lies in `L[w]`. Write `Chain(z)` for
"`z` codes `⟨a_β⟩_{β<δ}` with `Gen(a_β, ⟨a_γ⟩_{γ<β})` for all `β < δ`". It is
also `Π¹₂`.

### Rigidity breaks Schilhan's homogeneity step, concretely

**Proposition 25** [paper, using Jensen's uniqueness theorem **[classical]**:
in `L[a]`, `a` is the only `J^L`-generic real]. The `Σ¹₃` sentence

```
φ₀ = ∃x (Gen(x, 0) ∧ x(0) = 0)
```

holds in `L[a]` iff `a(0) = 0`. So it is decided by some conditions but
not by `1`. In `W_{J*}` the stage-0 real is still the only `J^L`-generic.
This is the iterated form of uniqueness **[expected]**. So the `Σ¹₃` theory
of `W_{J*}` depends on the generic.

This is exactly Step 5 of Schilhan's Thm 3.4 failing ("if some condition
forces it, so does 1"). It does *not* by itself give a counterexample. The
ω₂-iteration that extends `W_{J*}` has the same `a_0`, so it agrees on
`φ₀`. Sentences that pin down particular generics behave the same in both
universes.

### What `Π¹₃` sentences can say about chains

`Chain` is `Π¹₂`. In a `Π¹₃` sentence `∀x ψ(x)` with `ψ` `Σ¹₂`, it can occur
only *negatively*, for example `∀x ∀z (Chain(z) → ψ′(x, z))`, which is
`Π¹₃` when `ψ′` is `Σ¹₂`. Two examples:

- `σ_comp = ∀x ∀z (Chain(z) → x ∈ L[z] ∨ z ∈ L[x])`: "every real is
  comparable with every chain". This is `Π¹₃`. If the degrees of `W_{J*}`
  are linear, as for Sacks iterations **[expected]**, then `σ_comp` holds
  there, and for the same reason in the ω₂-iteration. So it does not imply
  CH.
- `∀x ∃z (Chain(z) ∧ x ∈ L[z])`: "every real is below a chain". Together
  with "every chain is countable" this would give CH, but it asserts that
  a chain *exists*, so it is `Π¹₄`.

**Observation 26** [paper]. Every statement I have found that uses chains
and implies CH needs a chain to *exist* below each real, and so is at
least `Π¹₄`. The reason is structural. `Π¹₃` sentences constrain all
chains universally, but they cannot assert that chains cover the reals.
This matches the Sacks case, where the CH-implying sentence `σ_count` was
`Π¹₅`.

### Where the real obstruction is

Schilhan's reflection has two steps that are specific to Sacks forcing:

1. *Order-type invariance* (his Lemma 3.3). The Sacks forcing at stage `β`
   does not depend on the past, so a support `C` can be moved onto any set
   of the same order type. In `W_{J*}` the forcing at stage `β` is
   `J^{L[G_β]}`, built from *all* of `G_β`. Moving the coordinates of `C`
   changes which forcing they are generic for. So Lemma 3.3 has no direct
   analogue.
2. *Homogeneity.* This fails by Proposition 25.

Either failure could let a `Σ¹₃` fact of the ω₂-iteration be missing from
`W_{J*}`. The witness would be a real whose local type involves the
stage-`ω₁` forcing `J^{L[G_{ω₁}]}`. That forcing is built from an
`ω₁`-sequence that no real codes. By Observation 26, though, any such
witness must be described by a `Π¹₂` property of `L[x]`, and `Π¹₂`
properties can only assert genericity, not deny it.

**Next attack.** Look for a `Π¹₂` property `θ(x)` that holds for
`x = a_{ω₁}`, or some real of its degree, in the ω₂-iteration, and holds
for no real of `W_{J*}`. The first candidate: "`L[x]` contains chains of
every countable length, and all of them are initial segments of one
sequence". The work is to write this, or a consequence of it, as `Π¹₂`.
If no such `θ` exists, Observation 26 points towards the conjecture
holding for `W_{J*}` as well. Then the proof route is a rigid version of
Schilhan's Lemma 3.3 that re-indexes only along the actual generic
sequence, using genericity of `G_{ω₁}` instead of homogeneity.

## 7k. Twelfth pass: looking for a `Π¹₂` type that separates the two Jensen iterations

Written 2026-11-29. Notation is as in §7j. `W₁ = W_{J*} = L[G_{ω₁}]` and
`W₂ = L[G_{ω₂}]` is the length-`ω₂` iteration that extends it. Since
`Σ¹₃` is upward absolute, the conjecture fails at `W₁` only if some `Π¹₂`
property `θ(x)` holds for a real of `W₂` and for no real of `W₁`. Write
`θ(x)` as `L_{ω₁}[x] ⊨ ψ`, with `ψ` a `Π₁` sentence.

Standing assumption, **(U)** [expected; the iterated form of Jensen
uniqueness, not checked]: in `W₂`, for each `β`, the only
`J^{L[G_β]}`-generic real over `L[G_β]` is `a_β`.

### Chains do not see past `ω₁`

**Proposition 27** [paper, assuming (U)]. `W₁` and `W₂` have exactly the
same chains. In both models they are the initial segments
`⟨a_β⟩_{β<δ}` with `δ < ω₁`.

*Proof.* Let `z = ⟨b_β⟩_{β<δ}` be a chain in `W₂`. A real can only code a
sequence of countable length, so `δ < ω₁`. By (U), `b_0 = a_0`. If
`b_γ = a_γ` for all `γ < β`, then `b_β` is `J^{L[G_β]}`-generic over
`L[G_β]`, so `b_β = a_β` by (U). ∎

So the reals added at stages `≥ ω₁` never occur in a chain. No sentence
built from `Chain`, at any level, separates `W₁` from `W₂`. Any separating
`θ` has to talk about genericity over an `ω₁`-sequence that no real codes.

### The natural separating sentence is `Σ¹₄`

Suppose, as for Sacks (Prop 17), that `a_{ω₁}` constructs every real of
`W₁` **[expected]**. Then `L[a_{ω₁}]` contains every chain. It has
`ω₁^{L[a_{ω₁}]} = ω₁` and Chain is absolute, so `L[a_{ω₁}]` can define
`G_{ω₁}` as the union of its chains. Hence
`L[a_{ω₁}] = L[G_{ω₁}][a_{ω₁}]`.

Jensen genericity is local: `x` is `J^{L[c]}`-generic iff, for every
`δ < ω₁`, `x` lies on a tree of the antichain sealed at level `δ`. That
antichain is computed from `c↾δ`. So the property

> `θ₂(x)`: for every chain `z ∈ L_{ω₁}[x]`, `x` passes the level-`len(z)`
> test computed from `z`, and chains in `L_{ω₁}[x]` exist of every
> countable length

holds for `x = a_{ω₁}` in `W₂`. It fails for every real of `W₁`, because a
real of `W₁` lies in some `L[G_α]` with `α < ω₁` and so has no chain of
length `> α` in its `L[x]`.

**Proposition 28** [paper, assuming (U) and the expected max-degree fact].
`∃x θ₂(x)` is a `Σ¹₄` sentence that is true in `W₂` and false in `W₁`.
`θ₂` is `Π₂` over `L_{ω₁}[x]`. The hypothesis `Chain(z)` is `Π₁` and sits
under a universal quantifier, and "chains of every length exist" is
`∀∃`.

This parallels Schilhan's Cor 3.8 (`Σ¹₄` reflection when the cofinality is
above `ω`). Every variant I tried keeps `Chain(z)` as a hypothesis. That
costs one quantifier, exactly as in Observation 26.

**Observation 29** [heuristic]. Genericity over `L[w]` is `Π₁`. A `Π¹₂`
type can therefore *assert* genericity, but it can only *use* a chain as a
hypothesis at the cost of a quantifier. The extra information `a_{ω₁}`
carries, "generic over the union of all chains", appears to sit exactly
one level too high for `Σ¹₃`. I have no proof that no cleverer `θ` exists.

### Why the usual reflection argument fails, located precisely

Take `x ∈ W₂` with `θ(x)`. Take a countable `N ≺ L_{ω₃}[G_{ω₂}]` that
contains `x`, and collapse it to `N̄ = L_γ[Ḡ]`. Let `δ = N ∩ ω₁`. Then
`Ḡ↾δ = G_δ`, and the next coordinate of `Ḡ` is `a_{ω₁}` itself, because
reals are fixed by the collapse. In `N̄`, `a_{ω₁}` is generic over
`L_γ[G_δ]` for the collapse of `J^{L[G_{ω₁}]}`. That collapse is the
level-`δ` approximation `J_δ^{L[G_{ω₁}]}`.

In the Sacks case one replaces `N̄` by a class model `L[g]`, with `g`
generic over `L` for an iteration of countable length. Then `θ(x)` holds
in a model that is correct for `Π¹₂`. Here that would need `g = G_δ⌢a⌢…`
with `a` being `J^{L[G_δ]}`-generic over `L[G_δ]`. By (U) the only such
`a` is `a_δ`, so `N̄` is a *fake chain*. **Rigidity blocks re-indexing at
exactly this coordinate.** The only remaining option is to put `a_δ`
in the place of `a_{ω₁}`.

### The rigid replacement for Schilhan's Lemma 3.3

Placing `a_δ` there works if the iteration is **coherent**:

> **Lemma C** (coherence) [open, and it depends on the design]. For club
> many `δ < ω₁`, the first `δ` levels of `J^{L[G_{ω₁}]}` equal the first `δ`
> levels of `J^{L[G_δ]}`, and the antichains sealed at those levels are
> the same.

Each level of Jensen's construction uses `◇`, and only the part of the
model built before that level. So Lemma C should hold when every stage uses
the canonical `◇`-sequence of `L[G_α]` and looks only at `L_ξ[G_α↾ξ]` at
level `ξ`. A non-canonical choice of `◇`-sequences could break it.

**Conjecture 30** [open]. If the Jensen iteration is coherent, then
`W₁ ≡_{Σ¹₃} W₂`. The sketch: `p ⊩ θ(τ(ȧ_{ω₁}))` with `θ` `Π₁` over
`L_{ω₁}`. By coherence and the genericity of `G_{ω₁}`, for stationarily
many `δ` the same condition forces the same thing about `a_δ` over
`L[G_δ]`. The step that needs proof is that the forcing relation for a
`Π₁`-over-`L_{ω₁}` statement is decided by the levels built before
`δ`.

This gives a dichotomy that a counterexample hunt can use. A coherent
Jensen iteration should satisfy the conjecture's Σ¹₃ form. A
counterexample, if one exists, must come from an *incoherent* rigid
iteration. In such an iteration the forcing at stage `ω₁` is not
approximated by the forcings at stages `δ < ω₁`.

**Next attack.**
1. Prove Lemma C for the canonical construction. This is bookkeeping in
   Jensen's `◇` construction.
2. Prove the forcing-relation step of Conjecture 30. The model is Jensen's
   own proof that a `J`-generic is a `Π¹₂` singleton. That proof is local
   in exactly the needed way.
3. If 1 and 2 go through, `W_{J*}` is ruled out. The remaining
   counterexample space is then incoherent rigid iterations.
4. Check (U) and the max-degree fact against the literature: Kanovei–
   Lyubetsky on iterated Jensen forcing, and Abraham's "a minimal model
   for ¬CH" style results.

## 7l. Thirteenth pass: coherence holds; the gap is height, not levels

Written 2026-11-29.

**A caveat first.** `W₁ ≢_{Σ¹₃} W₂` would not by itself be a counterexample.
A counterexample needs the `Π¹₃` theory of `W₁` to prove CH over ZFC. That
means every ¬CH universe would have to contain a witness for each `Σ¹₃`
fact of `W₂` that `W₁` lacks, not only `W₂` itself. Settling `W₁ ≡_{Σ¹₃} W₂`
does rule `W₁` out. A separation is only the first half of a
counterexample.

### Lemma C holds for the canonical construction

Use Jensen's construction as in Jech, Thm 28.1, relativised to a set
`A ⊆ ω₁`. Level `λ` is built from `M_λ^A`, the least `L_γ[A∩λ]` that
satisfies ZF⁻, contains `⟨Q_ξ⟩_{ξ<λ}`, and has `λ = ω₁^{L_γ[A∩λ]}`. Every
maximal antichain is sealed at club many `λ`. This is the usual
condensation argument for `L[A]`: a countable `N ≺ L_{ω₂}[A]` collapses
to `L_γ̄[A∩λ]` with `λ = N∩ω₁`. At stage `α`, let `A_α ⊆ ω₁` code `G_α`
block by block, with `a_β` written on `[ω·β, ω·β+ω)`.

**Lemma C** [paper, proved here]. For every `δ ≤ ω₁` that is closed under
`β ↦ ω·β + ω`, and every `λ ≤ δ`, level `λ` of `J^{L[A_{ω₁}]}` equals level
`λ` of `J^{L[A_δ]}`. The antichains sealed there are also the same.

*Proof.* By induction on `λ`. Level `λ` depends only on `⟨Q_ξ⟩_{ξ<λ}` and on
`A∩λ`. And `A_{ω₁} ∩ λ = A_δ ∩ λ` when `λ ≤ δ`. ∎

So the canonical Jensen iteration is coherent. The bookkeeping step in
the §7k plan is done.

### What coherence does not give: height

One-step case of Conjecture 30. Let `x = f(a_{ω₁})` with `T₀ ⊩ θ(f(ȧ))`.
Here `T₀ ∈ J^{W₁}`, `f` is coded in `W₁`, and `θ(x) ⟺ L_{ω₁}[x] ⊨ ψ` with
`ψ` a `Π₁` sentence. By genericity of `G_{ω₁}` and Lemma C, stationarily
many `λ` have `a_λ ∈ [T₀]`. Also, `a_λ` and `a_{ω₁}` are both generic over
the *same* countable model `M_λ` for the same `Q_{<λ}`.

**Proposition 31** [paper]. This gives `L_λ[f(a_λ)] ⊨ ψ` for such `λ`. That
is `ψ` up to height `λ`, not `θ(f(a_λ))`, which needs `ψ` up to `ω₁`. Two
routes to full height fail:

1. *Elementarity.* We would want an embedding of the collapse
   `L_γ̄[A∩λ]` into `L_{ω₂}[A_λ]` that fixes reals. In the collapse, `A∩λ`
   is unbounded in `ω₁^{L_γ̄[A∩λ]} = λ`. In `L[A_λ]` it is bounded in `ω₁`.
   So no such embedding exists.
2. *Choosing λ in the club.* We would want `λ ∈ C_x = {λ : L_λ[x] ≺_{Σ₁}
   L_{ω₁}[x]}` with `x = f(a_λ)`. If `x` constructs `G_λ`, then the `Σ₁`
   sentence "the decoding of `x` stops at some ordinal" has its least
   witness at height `≥ λ`. So `λ ∉ C_x`, and the diagonal set is empty.

So coherence makes `a_λ` and `a_{ω₁}` agree on everything checked *below*
`λ`. The remaining question is whether `ψ` can depend on what happens
*above* `λ`. In the Sacks case the class model `L[s̄↾C]` supplies full
height. Rigidity removes exactly that model.

### A `Σ¹₃` separation would come from local decoding

Say a real `x` **locally decodes** an `ω₁`-chain if there is a `Δ₁`-over-
`L_{ω₁}[x]` map `β ↦ y_β`, total on `ω₁`, such that

```
ψ_dec(x):  ∀β  Gen(y_β, ⟨y_γ⟩_{γ<β})
```

holds. Since `Gen` is `Π₁` and the map is `Δ₁`, `ψ_dec` is `Π₁`, so
`θ_dec(x) = "L_{ω₁}[x] ⊨ ψ_dec"` is `Π¹₂`.

**Proposition 32** [paper, assuming (U)]. No real of `W₁` satisfies
`θ_dec`. So if some real of `W₂` locally decodes an `ω₁`-chain, then
`∃x θ_dec(x)` is a `Σ¹₃` sentence true in `W₂` and false in `W₁`.

*Proof.* By Prop 27 every initial segment of the decoded sequence is a
true chain. So the decoded sequence is `G_{ω₁}`. But `G_{ω₁} ∉ L[x]` for
every `x ∈ W₁`, since such an `x` lies in some `L[G_α]` with `α < ω₁`. ∎

**The Sacks comparison.** For Sacks, Schilhan's Cor 3.5 gives
`W_S ≡_{Σ¹₃} L^{S_ω₂}`. Combined with the max-degree fact, the Sacks
version of Prop 32 shows that `s_{ω₁}` does *not* locally decode `s̄↾ω₁`.
The Sacks real constructs those reals, but only at heights that no `Δ₁`
map can predict. Jensen uniqueness changes one thing here. `a_β` is
*the unique* generic in `L[x]`, so it can be picked out without a choice.
That is the one way rigidity could let local decoding go through where
Sacks fails.

**Question 33** [open, and decisive for `W_{J*}`]. Does `a_{ω₁}`, or some
real of `W₂`, locally decode `G_{ω₁}`? Equivalently: is the function
`β ↦ (least height at which a_β appears in L[x])` bounded by a function
that is `Δ₁` over `L_{ω₁}[x]`?

- Yes gives a `Σ¹₃` separation (Prop 32). Then test whether the `Π¹₃`
  theory of `W₁` proves CH.
- No suggests `W₁ ≡_{Σ¹₃} W₂`, by the same mechanism as for Sacks. The
  next proof step is to show that every `Π₁` type is "height-blind" in the
  sense of Prop 31.

**Next attack.** Work out *how* `a_{ω₁}` constructs the reals of `W₁`. This
is the max-degree fact, so far assumed. Over a ground with `ℵ₁` reals, a
perfect-tree generic reads off a well-order of those reals from the
splitting pattern of the trees it passes through. In Jensen's
construction the trees at level `λ` are built inside `M_λ`. If `M_λ` already
contains `a_β` for `β < λ` at a height computable from `λ`, the decoding is
local. Check this against the canonical construction, which is concrete
enough to inspect.

## 7m. Fourteenth pass: how `a_{ω₁}` constructs the earlier reals

Written 2026-11-29.

### Where the max-degree fact comes from

If the constructibility degrees of `W₂` are linearly ordered, then
`a_{ω₁}` constructs every real of `W₁`. This is the same argument as for
Sacks. Any `r ∈ W₁` lies in some `L[G_α]` with `α < ω₁`. Since
`a_{ω₁} ∉ L[G_α]`, linearity forces `r ∈ L[a_{ω₁}]`. Linearity for this
iteration is **[expected]**, by analogy with Sacks; it is not checked. So
the max-degree fact used in Props 28 and 32 reduces to linearity.

But linearity is a *non-local* reason. It says that `r ∈ L[a_{ω₁}]`, but not
at what height or by what recipe. The question of §7l is about the recipe.

### Correction to the definition in §7l

"`Δ₁` map, total on `ω₁`" is not enough for Prop 32. Saying that a `Σ₁`
map is total is `∀β ∃y`, which is `Π₂`, and that pushes `θ_dec` back up to
`Π¹₃`. Without the totality clause, a real of `W₁` can satisfy `ψ_dec`
vacuously. **Corrected definition.** `x` *locally decodes* `A ⊆ ω₁` if
there is a `Δ₀` formula `φ₀` and a `Σ₁` function `F`, total in every
`L_{ω₁}[x]`, such as "least `x`-admissible above `ξ`", with

```
ξ ∈ A  ⟺  L_{F(ξ)}[x] ⊨ φ₀(ξ)      for all ξ < ω₁.
```

Then decoding never fails in any `L_{ω₁}[x]`. The sentence "every decoded
block is a chain over the earlier blocks" is `Π₁`, and Prop 32 goes through
as stated, with this reading. By `Σ₁` reflection, local decoding implies
`A∩λ ∈ L_{λ+1}[x]` for every `λ` in the club `C_x`.

### Almost-disjoint coding does decode locally

**Proposition 34** [paper, standard ingredients]. Work in `W₁ = L[A]`. Let
`⟨r_ξ⟩` be the canonical almost-disjoint family, with `r_ξ` the
`<_{L[A∩ξ]}`-least real almost disjoint from the earlier ones. Let `c` code
`A` by almost-disjoint forcing (`ξ ∈ A ⟺ c ∩ r_ξ` finite). Then `c` locally
decodes `A`: `r_ξ` appears at a canonical height above `ξ`, and the test
is arithmetic. So `∃x θ_dec(x)` is true in `W₁[c]` and in every extension
of it, and false in `W₁`.

So `Σ¹₃` separations of `W₁` from ¬CH universes *exist*: extend `W₁[c]` to
¬CH. This is not a counterexample. Almost-disjoint forcing adds Cohen
reals, and every such universe violates part of `W₁`'s `Π¹₃` theory
anyway. What matters is whether *some* ¬CH universe has the same `Σ¹₃`
theory as `W₁`. The natural candidate is the ordinary `W₂`, so the question
is whether ordinary Jensen forcing codes in this way.

### Ordinary Jensen forcing does not obviously code

**Proposition 35** [paper, as an analysis of the natural recursion]. The
natural way for a real `b` to recover `A` runs by recursion along limit
levels `λ`. Given `A∩λ₀`, find the next block, a real `r`, such that `b`
passes the level-`λ` test of the construction built from `A∩λ₀ ⌢ r`.
Two steps break locality:

1. *Search.* `r` ranges over all reals of `L[b]`. Nothing bounds the
   height at which `a_β` appears in `L[b]`. That is an unbounded `∃`.
2. *Identification.* Many `r` pass a single level test, and constructible
   fakes pass all the level tests up to any countable level. Only "`r` is
   `J^{L[A∩λ₀]}`-generic" pins `r = a_β`, by (U), and that is `Π₁`.

Together these give a `Σ₂` recursion step. That is exactly the `Δ₂`
definition of `A` over `L_{ω₁}[a_{ω₁}]` behind Prop 28, and so `Σ¹₄`.
Prop 34 has neither problem: the reference reals `r_ξ` are chosen
canonically from `A∩ξ`, and the generic `c` only has to answer a yes/no
question about each of them. Jensen trees carry no such pre-chosen
reference objects for the *next* generic real.

**Conjecture 36** [open; it sharpens Conjecture 30]. In the ordinary
length-`ω₂` Jensen iteration, no real locally decodes `G_{ω₁}`. Moreover,
every `Π₁` type over `L_{ω₁}[x]` of a real `x ∈ W₂` is realised in `W₁`, so
`W₁ ≡_{Σ¹₃} W₂`, and `W_{J*}` is not a counterexample.

Where this leaves the search. With the evidence so far (Props 27, 28, 31,
35), the canonical rigid iterations behave like Sacks at the `Σ¹₃` level,
and only *coding* forcings separate. Coding forcings bring Cohen reals,
and with them Corollary 9. A counterexample would therefore need a forcing
that codes locally without adding Cohen reals over any `L[r]`. I do not
know whether such a forcing exists.

**Question 37** [open; *withdrawn as a counterexample route in §7n*]. Is there a proper
forcing over `W₁`, adding no Cohen or random reals over any `L[r]`, after
which some real locally decodes `A`? Perfect-tree coding, where the
reference objects are trees chosen canonically from `A∩ξ` and the generic
decides membership by which tree it enters, is the natural candidate.
Jensen's "coding the universe" machinery uses exactly this kind of step.

**Next attack** (superseded by §7n).
1. Question 37. Try to build a Sacks-property forcing that codes `A` by
   tree choice. The test is whether the decoding stays at bounded height.
2. In parallel, prove Conjecture 36's first clause directly. Show by a
   genericity argument that `T ⊩ "ȧ locally decodes A"` fails for every
   `T`. The plan is a density argument at a level `λ` where two
   different continuations of `A∩λ` are both consistent with `T`.

## 7n. Fifteenth pass: a logic correction, and the right test

Written 2026-11-29.

### Correction: separations are not evidence for a counterexample

Let `T_W` be the `Π¹₃` theory of a universe `W` with `∀r (ℝ ⊄ L[r])`. By
compactness, `W` supports a counterexample to the conjecture iff
`ZFC + T_W ⊢ CH`. That holds iff **no** ¬CH universe satisfies `T_W`. So:

- One ¬CH universe that *agrees* with `W` at `Σ¹₃` rules `W` out.
- A ¬CH universe that *disagrees* with `W` proves nothing. Prop 34 (`W₁`
  followed by almost-disjoint coding) is of this kind, and so would be any
  answer to Question 37.

§7m drew the wrong conclusion here. It said a counterexample "would need a
forcing that codes locally without adding Cohen reals". That is backwards.
Question 37 is therefore withdrawn as a route to a counterexample. Prop 34
stays as a remark: `W₁` disagrees with *some* ¬CH universes at `Σ¹₃`.

The tests that matter are agreement statements. For `W₁ = W_{J*}` there
are two natural ¬CH candidates:

1. the ordinary length-`ω₂` Jensen iteration `W₂` (Conjecture 36);
2. the Sacks iteration over `W₁`, `M_S = W₁^{S_{ω₂}}`.

For a counterexample, *both* must disagree with `W₁`, and so must every
other ¬CH universe. A real counterexample proof would need a single `Π¹₃`
sentence true in `W₁` that every ¬CH universe violates. The only
CH-forcing `Π¹₃` sentences we know of are the Cor 9 type, "no `P`-generics
over any `L[r]`", and `W₁` must satisfy one of them that the Sacks and
Cohen-type models fail.

### Rigidity also blocks the transfer lemma

Theorem 8 needs `W` to contain `P`-generics over `L[r]` *through every
condition*. `W₁` contains Jensen generics over each `L[G_α]`, but by (U)
only one, so only through the conditions that `a_α` happens to meet.
Theorem 8 cannot be used with `P = J`. This is the third place rigidity
blocks a tool, after Schilhan's homogeneity step (Prop 25) and the
re-indexing step (§7k).

### The Sacks candidate `M_S`

**Proposition 38** [lit + paper].
1. `W₁ ≺_{Σ¹₃} W₁[s]` for one Sacks real `s`. This follows from Ikegami's
   Thm 1.2 with Brendle–Löwe, since `W₁ ⊨ ∀x ∃y ∉ L[x]`: every `x` lies in
   some `L[G_α]`, and `a_α ∉ L[x]`. **[lit]**
2. `W₁[s̄↾ω₁] ≡_{Σ¹₃} M_S`, by Schilhan's Cor 3.5 (with the witness gap
   flagged in §7f). **[lit]**
3. So `M_S` agrees with `W₁` iff `W₁ ≡_{Σ¹₃} W₁[s̄↾ω₁]`. This is Lemma G′
   for `W = W₁`. By Prop 19 it splits on one question:

**Question 39** [open, and decisive for `M_S`]. Does a single Sacks real
`s` over `W₁` construct every real of `W₁`?

- *No (case A persists).* Then `W₁[s] ⊨ ∀x ∃y ∉ L[x]` again, and part 1
  repeats at every successor stage. Lemma G′ for `W₁` then reduces to the
  limit-stage sub-lemma (b) alone.
- *Yes (case B).* Then `ℝ^{W₁[s]} ⊆ L[s]`. The rest of the iteration is
  a Sacks iteration over a universe whose reals are constructible from
  one real, so Σ¹₃ facts can change there. This is the case in which `M_S`
  could disagree with `W₁`.

By Lemma 20, a Sacks real over `W₁` constructs `y` iff the generic meets a
perfect tree all of whose branches construct `y`. So Question 39 asks
whether, below every perfect tree `T₀ ∈ W₁`, there is a perfect subtree
all of whose branches construct `y`. Rigidity gives a handle on this. By
Prop 27 and (U), `G_γ ∈ L[b]` iff `L[b]` contains *some* chain of length
`γ`. So constructing `y ∈ L[G_γ]` reduces to constructing a chain. A
chain is a `Π¹₂`-identifiable object, and `L[b]` can find it by search:
it never has to be handed the tree `T₀`. That is the reason to expect case
B, as for the Sacks model `W_S` (Prop 17). Recall that §7g refuted the
version that would work over *any* ground.

**Next attack.** Decide Question 39. Try to build, below a given perfect
`T₀ ∈ L[G_α]`, a perfect subtree whose branches all construct a chain of
length `α+1`, by coding `a_0, a_1, …` into the splitting pattern relative
to a canonical subtree that `L[b]` can rebuild from the chain it has found
so far. If this works (case B), the comparison between `W₁[s]` and `M_S`
becomes a Sacks iteration over `L[s]`. Then check Σ¹₃ agreement there
directly. If it fails (case A), go to the limit sub-lemma (b).

## 7o. Frozen-list pass 1 of 3: a direct route, and the finite case

Written 2026-11-29. After a scope review the open list is frozen
(see the checklist file). The conjecture is reduced below to a single
descriptive-set-theory lemma. That lemma is proved here for finite
iterations. Only the limit case is open.

Notation. `H` is the hypothesis `∀r (ℝ ⊄ L[r])`. `S_λ` is the
countable-support Sacks iteration of countable length `λ`. An *iterated
perfect set* `q ⊆ (2^ω)^λ` is a condition in continuous-fibre form: a
perfect tree for coordinate 0, and for each later coordinate a perfect
tree depending continuously on the earlier coordinates. These are dense
in `S_λ`, and every real of `W[s̄↾λ]` is `f(s̄↾λ)` for a continuous `f`
coded in `W`. Both are standard continuous-reading facts (Schilhan
Fact 2.6). Fix a real `r`. Call `z ∈ (2^ω)^λ` **strongly new over `r`** if
`z_β ∉ L[r, z↾β]` for every `β < λ`.

### The iterated Mansfield–Solovay lemma

> **Lemma M_λ.** Let `Y ⊆ (2^ω)^λ` be `Σ¹₂(r)` and `q` an iterated perfect
> set coded in `L[r]`. If `Y ∩ [q]` contains a sequence that is strongly
> new over `r`, then `Y ∩ [q] ⊇ [q′]` for an iterated perfect set
> `q′ ≤ q`. Moreover, `[q′] ⊆ Y` is witnessed by an embedding into the
> Shoenfield tree of `Y`, so it holds in every outer universe. And "such a
> `q′` exists" is a `Σ¹₂(r)` statement.

`M_1` is the Mansfield–Solovay perfect set theorem **[classical]**. The last
clause holds because a perfect embedding into the Shoenfield tree, with
its countably many ordinals coded by a real, is a `Π¹₁` object.

### The reduction

**Theorem 41** [paper]. Assume `W ⊨ ZFC + H` and Lemma `M_λ` holds in `W`.
Then `W ≺_{Σ¹₃} W[s̄↾λ]` for real parameters in `W`.

*Proof.* Suppose `W[s̄↾λ] ⊨ θ(f(s̄↾λ))`, with `θ` `Π¹₂` and `f` continuous
and coded in `W`. Some iterated perfect set `q ∈ W` in the generic forces
`θ(f(ṡ))`. Let `Y = {z ∈ [q] : ¬θ(f(z))}`. This is `Σ¹₂(r)`, where `r`
codes `q`, `f` and the parameters.

1. No iterated perfect `q′ ≤ q` has `[q′] ⊆ Y` *absolutely*, meaning via
   an embedding into the Shoenfield tree of `Y`. Such an embedding gives
   `[q′] ⊆ Y` in `W[s̄↾λ]`, so `q′ ⊩ s̄ ∈ Y`, contradicting
   `q′ ≤ q ⊩ θ(f(ṡ))`. (Plain inclusion `[q′] ⊆ Y` is `Π¹₃` in the code of
   `q′` and need not be upward absolute; `M_λ` supplies exactly the
   absolutely contained kind.)
2. By `M_λ` in `W`, then, `Y ∩ [q]` contains no strongly new sequence.
3. `H` holds in `W`, so we can build a strongly new `z ∈ [q]` in `W`, by
   recursion on `β < λ`. Take any `y_β ∉ L[r, z↾β]` and set
   `z_β = h(y_β)`, where `h` is the canonical homeomorphism of `2^ω` onto
   the fibre `q_β(z↾β)`, computed from `r` and `z↾β`. Then `z_β` computes
   `y_β` relative to `r` and `z↾β`, so `z_β ∉ L[r, z↾β]`.
4. So `z ∉ Y`. That is, `W ⊨ θ(f(z))`. ∎

*Wording of step 1 corrected after J4 item 4b (2026-12-01).* On the
current route this step is **bypassed**: the J4 report observes that the
weaker antecedent

> **(P_λ)** if `Y ∩ [q]` contains a sequence strongly new over `r`, then
> some `q′ ≤ q` forces `s̄ ∈ Y`

suffices for Theorem 41 (state step 1 as "no `q′ ≤ q` forces `s̄ ∈ Y`"), and
`M_λ` implies (P_λ). #95's Theorem G_λ outputs such a forcing condition
directly, so the route of `J1-STATUS-AND-CONDITIONAL-THEOREM.md` (#119)
does not use the absolute-containment clause at all. Also (J4 item 4e):
the corollary below needs `M_λ`, or (P_λ), only in `W`, not in every
universe of `H`.

**Corollary.** If `M_λ` holds for every countable `λ` in every universe of
`H`, then `W ≺_{Σ¹₃} W[s̄↾ω₁]`, since stage `ω₁` adds no new reals. This is
Lemma G′. With Schilhan's Cor 3.5 and Theorem 16, **the conjecture
follows**.

This route avoids several earlier obstacles:
- claim (i), the strongly-arboreal coding of `S_α` for Ikegami's Thm 4.1;
- the `(*)` assumption;
- sub-lemma (a);
- the case split (A)/(B) of Prop 19. It never matters whether an
  intermediate stage satisfies `H`, because every witness is built in `W`.

For `λ = 1` the proof gives back Ikegami–Brendle–Löwe's one-step theorem,
using only Mansfield–Solovay. That is a sanity check that `H` is exactly the
right hypothesis.

### The finite case

**Proposition 42** [paper]. `M_n` holds for every finite `n`, in every
universe of `H`. Hence `W ≺_{Σ¹₃} W[s̄↾n]` for every `n < ω`.

*Proof sketch, by induction on `n`.* Assume `M_{n-1}`, relativised to every
real. Let `z ∈ Y ∩ [q]` be strongly new over `r`. Put

```
Z = {x₀ ∈ [q₀] : the section Y_{x₀} ∩ [q(x₀)] contains an iterated
                 perfect set of length n−1 with a Shoenfield embedding}.
```

By the last clause of `M_{n-1}`, `Z` is `Σ¹₂(r)`. Also `z₀ ∈ Z`, because
`z↾[1,n)` is strongly new over `(r, z₀)`. And `z₀ ∉ L[r]`. So by
Mansfield–Solovay, `Z ⊇ [T₀]` for a perfect `T₀ ≤ q₀`. The pairs
`(x₀, e)`, where `e` codes such an embedding for the section at `x₀`, form
a `Π¹₁(r)` set. Kondo uniformisation gives a `Π¹₁(r)`-graph choice
`x₀ ↦ e(x₀)` on `Z`.

Each set `{x₀ : e(x₀)↾k = σ}` is `Δ¹₂(r)` relative to `Z`. Under `H`, all
`Σ¹₂` sets are Sacks-measurable (Brendle–Löwe; Ikegami Prop 2.10
**[checked]**). So a fusion over `k` gives a perfect `T₀′ ≤ T₀` on which
`e` is continuous. Then `q′ = (T₀′, x₀ ↦ tree of e(x₀))` is an iterated
perfect set with `q′ ≤ q`. "`e(x₀)` is a valid embedding for every
`x₀ ∈ [T₀′]`" is `Π¹₁`, so it is absolute, and `[q′] ⊆ Y` holds in every
outer universe. The `Σ¹₂` clause holds because the whole construction is
witnessed by a `Π¹₁` object. ∎

### What is left

**Lemma `M_ω`** (and with it every limit `λ`) is the single open item.
Peeling off the first coordinate as above turns `M_ω` into `M_{1+ω} = M_ω`,
so the induction does not terminate at limits. A real proof needs a
fusion that handles infinitely many coordinates at once. The natural model
is Mansfield's own derivative argument on the Shoenfield tree, run along
the iterated-perfect-set structure, with the strongly new sequence
keeping each derivative step nonempty.

If `M_ω` fails, the failure is a concrete `Σ¹₂` set of `ω`-sequences. It
contains a strongly new sequence but no iterated perfect set. Theorem 41's
proof then shows which `Σ¹₃` sentence can change between `W` and
`W[s̄↾ω]`. That is the counterexample candidate, and the only one to
test.

**Next (pass 2 of 3).** Attempt `M_ω` by a fusion of the Mansfield
derivative, and write out the continuous-reading facts used above.

## 7p. Frozen-list pass 2 of 3: splitting `M_ω` by the size of `L[r]`

Written 2026-11-29. Fix the real `r` from Theorem 41's proof. It codes
the condition `q`, the name `f` and the parameters of `θ`. What Theorem
41 needs at a limit `λ` is one consequence of `M_λ` for this `r`:

> **(★_r)** If `Y ⊆ [q]` is `Σ¹₂(r)` and contains no iterated perfect set
> with a Shoenfield embedding, then some `z ∈ [q] ∩ W` lies outside `Y`.

The proof splits into three cases, depending on how big `L[r]` is inside
`W`.

### Case (a): `ℵ₂^{L[r]} < ω₁`. Proved, with no `M_λ`

**Proposition 43** [paper]. If `ℵ₂^{L[r]} < ω₁`, then (★_r) holds.

*Proof.* `L[r]` has only `ℵ₂^{L[r]}` subsets of `S_λ^{L[r]}`, which is
countably many in `W`. So below any condition in `L[r]`, a fusion in `W`
builds an iterated perfect set `q′` every branch of which, in `W` or in any
outer universe, is `S_λ^{L[r]}`-generic over `L[r]`. Meeting each of
countably many dense sets is a `Π¹₁` property of the branch.

Work in `L[r]`, and pick `q″ ≤ q` that decides `ṡ ∈ Y`.

1. If `q″ ⊩ ṡ ∉ Y`, take a generic `z ∈ W` through `q″`. Then
   `L[r][z] ⊨ z ∉ Y`. By Shoenfield, since `L[r][z]` contains every
   ordinal, `z ∉ Y` in `W`. Done.
2. If instead `ṡ ∈ Y` is forced densely below `q`, take `q′ ≤ q` built
   as above. Every branch of `q′` is generic over `L[r]` and passes below
   a condition forcing `ṡ ∈ Y`. So it lies in `Y` by Σ¹₂ upward
   absoluteness, and this holds in every outer universe. That makes
   `[q′] ⊆ Y` absolute, against the hypothesis of (★_r). Strictly,
   (★_r) asks for a Shoenfield embedding, so use the version of (★_r)
   with "absolutely contained", which is what Theorem 41's step 1
   actually uses. ∎

### Case (b): `ω₁^{L[r]} = ω₁`. Reduced to analytic sets

Every countable ordinal then has a code in `L[r]`. The Shoenfield tree
writes `Y = ⋃_{ξ<ω₁} Y_ξ`, where `Y_ξ` is `Σ¹₁(r, c_ξ)` with `c_ξ ∈ L[r]`.
A sequence that is strongly new over `r` is strongly new over `(r, c_ξ)`,
because `L[r, c_ξ] = L[r]`. So (★_r) follows from:

> **Lemma `A_λ`.** Suppose `B ⊆ [q]` is `Σ¹₁(r)`, `ω₁^{L[r]} = ω₁`, and `B`
> contains a sequence strongly new over `r`. Then `B` contains an
> iterated perfect set.

For `A_ω`, use the **derivative** on finite sequences of reals. Let
`Γ_0 = ⋃_n Proj_n(B)`, take intersections at limit stages, and set

```
Γ_{α+1} = {u ∈ Γ_α : {x : u⌢x ∈ Γ_α} is uncountable}.
```

Each `Γ_α` is `Σ¹₁(r, c_α)`, uniformly. "An analytic section is
uncountable" is `Σ¹₁`, because it says that a perfect embedding exists.

**Proposition 44** [paper]. If `z ∈ B` is strongly new over `r`, then
`z↾n ∈ Γ_α` for every `n` and every `α < ω₁`.

*Proof.* By induction on `α`. At successors, the section of `Γ_α` at
`z↾n` is `Σ¹₁(r, c_α, z↾n)` and contains `z_n`. Since
`z_n ∉ L[r, z↾n] = L[r, c_α, z↾n]`, the section is not contained in
`L[r, c_α, z↾n]`, so it is uncountable. Limits are trivial. ∎

**Proposition 45** [paper]. If the derivative stabilises at a countable
stage, so that `Γ_{α*} = Γ_{α*+1}` for some `α* < ω₁`, then `A_ω` holds
for `B`.

*Proof.* Every `u ∈ Γ_{α*}` has an uncountable `Σ¹₁` section in `Γ_{α*}`,
and `z` shows that `Γ_{α*}` is nonempty. Fusion as in Prop 42 chooses
perfect fibres inside these sections, continuously, and produces `q′`.
Every branch `z′` of `q′` has all `z′↾n ∈ Proj_n(B)`.

- *For closed `B`* this already gives `z′ ∈ B`.
- *For analytic `B`*, run the same derivative on pairs `(u, σ)`, where
  `σ` is a finite piece of the witness. The perfect set theorem for
  `Σ¹₁` is proved the same way. ∎

### What is left

Two gaps remain. They are the whole of `F4`.

- **(G1) Stabilisation.** Does the derivative of a closed, or analytic,
  set of `ω`-sequences stabilise below `ω₁`? For closed subsets of `2^ω`,
  Cantor–Bendixson stabilises below `ω₁` because the basis is countable.
  Here each node is a finite sequence of *reals*, so that argument is not
  available, and the closure ordinal could be `ω₁`.
- **(G2) The mixed case** `ω₁^{L[r]} < ω₁ ≤ ℵ₂^{L[r]}`. Neither the coding
  argument of (b) nor the counting argument of (a) applies.

**What a failure looks like.** By Prop 44, a counterexample to `M_ω` is a
closed or analytic `B` that is coded in `L[r]` and whose derivative runs
for all `ω₁` stages. Some strongly new sequence survives every stage,
but the limit `Γ_{ω₁}` has sections with no perfect subset. Such sections
are `Π¹₂`-like. They can contain non-constructible points without
containing perfect sets, which is the classical failure of the perfect
set property at `Π¹₂` when `ω₁^{L[x]} = ω₁`. So the counterexample
candidate, if there is one, lives in case (b) and is built from an
`ω₁`-length rank. Ranks of this kind appear in the Kanovei–Lyubetsky
style Jensen constructions.

**Next (pass 3 of 3).** Decide (G1).
- Either prove stabilisation below `ω₁`. The candidate argument is the
  derivative computed inside `L[r]`, together with `ω₁^{L[r]} = ω₁` and a
  reflection argument.
- Or build a closed set whose derivative has length `ω₁`, and test
  whether a strongly new sequence can sit in it in some universe of `H`.

Then try (G2), or record it as the one open case, and stop as agreed.

## 7q. Frozen-list pass 3 of 3: proposed derivative (gaps remain after J1)

Written 2026-11-29. The intended result was `M_λ` for every countable `λ`,
with no case split on `L[r]`. **J1 status, 2026-11-30: this is not
established.** The false Lemma 49 and unresolved representation/fusion
steps block the application through Theorems 41 and 16. The arguments below
are retained for reference, not as a completed proof; the detailed findings
are linked in the dependency status.

### The change

§7p's derivative removed a node when its section was *countable*. That
made the derivative run along `Σ¹₁` sets with ordinal codes, which caused
both (G1) and (G2). The fix is Mansfield's own criterion, applied to trees
that live in `L[r]`. A section is kept when it is **not contained in
`L[r, u]`**. Such a section contains a perfect set, by Mansfield–Solovay,
whenever it is the projection of a tree in `L[r, u]`.

Let `Y ⊆ [q]` be `Σ¹₂(r)`, `Y = p[T]` with `T ∈ L[r]` the Shoenfield tree.
Arrange `T` so that level `n` reads the first `n` bits of coordinates
`< n` together with `n` witness ordinals. Work with pairs `(u, β̄)`, where
`u` is a finite (or, for general `λ`, initial) segment of coordinates and
`β̄` is a matching finite string of witness ordinals.

- `Γ_0 = {(u, β̄) : some (z, b) ∈ [T] extends (u, β̄)}`.
- `Γ_{α+1} = {(u, β̄) ∈ Γ_α : for some ordinal β′, the set
  S_{β′}(u, β̄) = {x : (u⌢x, β̄⌢β′) ∈ Γ_α} is not contained in L[r, u]}`.
- At limits, and for limit-length `u`, take intersections.

**Lemma 47** [paper; arbitrary-limit representation unproved after J1]. Each `Γ_α` is `p[U_α]` for a tree `U_α` on
`ω × Ord`. The sequence `⟨U_α⟩` is defined in `L[r]`, uniformly in `α`.

*Proof.* The step to `α+1` uses Mansfield: for a set `p[V]` with
`V ∈ L[r, u]`, being "not contained in `L[r, u]`" is equivalent to "there
is a perfect embedding into `V`". That is an existential statement about
a countable object with ordinal entries, so the result is again the
projection of a tree on ordinals, built in `L[r]` from `U_α`. Limits are
handled by product trees. ∎

The sets `Γ_α` decrease, so they stabilise at some ordinal `θ`: `Γ_θ =
Γ_{θ+1}`. The sketch intended to avoid requiring `θ < ω₁` by asserting
`U_θ ∈ L[r]`. **J1: that representation does not follow from stabilization;
the arbitrary-intersection/product-tree justification is invalid in general.**

**Lemma 48 (survival)** [paper; J1 validates the literal omega-prefix induction, not all stated lengths]. If `z ∈ Y` is strongly new over `r`, with
witness `b`, then `(z↾n, b↾n) ∈ Γ_θ` for every `n`.

*Proof.* Induction on `α`. At successors, `S_{b(n)}(z↾n, b↾n)` contains
`z_n`, and `z_n ∉ L[r, z↾n]`. ∎

No codes for countable ordinals appear in this intended criterion. **J1:
this does not settle case (G2)** without the representation and fusion
arguments. Finite lengths also need a terminal-node rule, and general
limit-length prefixes need a precise witness definition; neither is supplied
by this status update.

**Lemma 49 (fusion)** [false as stated, J1 item 1]. If `Γ_θ ≠ ∅`, then `Y` contains an
iterated perfect set `q′ ≤ q`, and the containment is absolute.

**Status:** the J1 report gives surviving descendants below a deleted root.
Root survival is a necessary correction for that example, not a sufficient
repair of the uniform refinement, fusion and coherent-witness gaps. The
following is the unsuccessful sketch, retained for reference.

*Sketch.* Build `q′` coordinate by coordinate with a countable-support
fusion. At a pair `(u, β̄) ∈ Γ_θ`, pick `β′` with
`S_{β′}(u, β̄) ⊄ L[r, u]`. Mansfield gives a perfect subset of it, together
with an embedding into the tree for `S_{β′}`.

For continuity in `u` and absoluteness, the embedding's values (finite
strings and ordinals) must be fixed piecewise on clopen pieces of the
earlier fibres. Do this by refinement. The sets of `u` that admit an
embedding extending a given finite partial assignment are projections of
trees in `L[r]`. Their union covers the current fibre `[t]`, and
`[t] ⊄ L[r, t]` by `H`. So some piece is not contained in `L[r, t]`, and by
Mansfield it contains a perfect subtree. Refine to that subtree, and
dovetail over all finite assignments and coordinates.

For a branch `z′` of `q′`, in any outer universe, the chosen witness
ordinals give `b′` with `(z′, b′) ∈ [T]`. Every finite node is checked at
a finite stage. So `z′ ∈ Y`. ∎

**Theorem 50** [proposed conclusion; not established by this proof after J1]. Under `H`, `M_λ` holds for every countable
`λ`. Hence, by Theorem 41, `W ≺_{Σ¹₃} W[s̄↾λ]` for every `λ < ω₁`, and so
for `λ = ω₁` too. That is Lemma G′. By Theorem 16 and Schilhan's Cor 3.5:

> **If a `Π¹₃` sentence implies CH (over ZFC), it implies that some real
> constructs all reals.** Equivalently, ZFC + ¬CH and
> ZFC + `∀r (ℝ ⊄ L[r])` prove the same `Σ¹₃` sentences.

The sketch proposed using segments `z↾β`, `β < λ`, and intersections at
limit lengths. J1 identifies missing definitions and preserved fusion data
there. The statement above and its headline consequence remain unproved
on this route; no counterexample to their strongly-new formulation is given.

### Historical consistency checks (not established by this sketch)

J1 also finds that the literal derivative fails the finite terminal-node
convention behind the `λ=1` check. The following historical expectations do
not remove its gaps or establish coverage of additional models. In
particular the written chain does not exclude the omega-one Laver model.

- **`λ = 1`.** The intended check was recovery of Mansfield–Solovay and
  Ikegami–Brendle–Löwe via Theorem 41. J1 identifies the omitted terminal
  rule in this displayed derivative; it does not validate the check as written.
- **The Sacks model `W_S` (Prop 11).** The theorem is about `Π¹₃`. The
  CH-implying sentence true in `W_S` is `Π¹₅`. There is no conflict, and
  `Π¹₃` is sharp in the sense that `Π¹₅` fails. `Π¹₄` is not settled.
- **Jensen models (§7j–§7n).** The proposed blanket coverage required
  Theorem 50; it is not established by this sketch. The earlier analyses
  are not re-audited or resumed by this status update.
- **Thm 5** (no `Σ¹₃` sentence implies CH) was the comparison motivating
  the proposed `Π¹₃` conclusion. That matching conclusion remains a
  conjecture on the present proof route after J1.

## 7r. What a referee must check

In order of risk:

1. **Lemma 49's fusion.** It needs piecewise-constant witness ordinals, it
   must produce *continuous* fibres for coordinate `β` depending only on
   `z↾β`, and it must dovetail over countably many coordinates. This is
   the least written-out step.
2. **Lemma 47.** The Mansfield equivalence "not contained in `L[r, u]`" ⟺
   "perfect embedding exists" is used for trees `U_α ∈ L[r]` of
   *arbitrary* ordinal height, uniformly in the parameter `u`. Mansfield's
   theorem is stated for trees in `L[r, u]`, so check uniformity.
3. **Theorem 41**, step 1. An iterated perfect set with continuous fibres,
   coded in `W`, is an `S_λ`-condition and forces the generic into its
   body (Schilhan Fact 2.6).
4. **Schilhan's Cor 3.5**, with the witness gap flagged in §7f. The final
   step from `ω₁` to `ω₂` relies on it.
5. **Theorem 16** (§7c): Lemma G′ ⇒ the conjecture.

## 8. Check log

- 2026-11-29: written. No script; every claim is tagged. Theorems 2, 4, 5,
  6 and Corollary 7 are proofs written here from classical ingredients
  (Shoenfield absoluteness, mutual genericity, homogeneity of Cohen
  forcing, PD regularity, Fubini) and have not been independently checked.
  The `L[U]`, `M_n`, Ultimate L and BPFA statements are from memory.
- 2026-11-29, second pass: §7a added. Theorem 8 and Corollary 9 strengthen
  Theorem 6 and Corollary 7 (one `r` suffices). Proposition 11 depends on
  the recalled degree structure R of the Sacks model, which is not checked.
- 2026-11-29, third pass: §7b added. Lemma 13 is standard. Proposition 14
  depends on R and Lemma H, and Proposition 15 on Lemmas G and H. Lemma G
  is open, and Lemma H is expected but not written out.
- 2026-11-29, fourth pass: §7c. Question 12 answered yes from Schilhan
  (arXiv 2506.15308, Cor. 3.5 and 3.8) and Ikegami (PP-2009-25, Thm 1.2),
  read by fetching the papers. R is corrected and checked (Schilhan
  Fact 2.4). Proposition 11 is unconditional. The conjecture reduces to
  Lemma G′ (Theorem 16), whose sub-lemmas (a) and (b) are open.
- 2026-11-29, fifth pass: §7d. Sub-lemma (a) is refuted by `W_S`
  (Proposition 17, from Schilhan's maximal degree at `λ = ω₁+1`). Lemma G′
  is reduced to (i) and (ii) through Ikegami Thm 4.1 / 1.3 (Theorem 18).
  Ikegami §4 has not yet been read past Claim 4.2.
- 2026-11-29, sixth pass: §7e. Ikegami read in full. Claim (i) is
  replaced by the expectation that the coded `S_α` is strongly arboreal,
  plus (ii′) (iterated Brendle–Löwe), using Thm 4.1 so that the unclear
  assumption (*) is not needed. (ii′) is open, with two named obstacles.
- 2026-11-29, seventh pass: §7f. Schilhan §2–3 read in detail. Three flags
  in the paper are recorded (Cor 3.8 scope, Cor 3.5 witness gap, Lemma
  2.7). Proposition 19 splits Lemma G′ into cases (A) and (B).
- 2026-11-29: Lemma H (§7b) is Kanovei, arXiv:math/9508206 (JSL 1999),
  Theorem 17. The statement was checked by the Freiling thread (PR #52
  §8f): for X, Y in Perf_ζ there is a homeomorphism respecting
  initial-segment projections and Perf sets, so cones are isomorphic to
  the whole forcing in the ground model. The proof has not been read, and
  neither has Kanovei's §7 link between Perf_ξ and the usual
  countable-support S_ξ. Proposition 14 now rests on that link, not on R
  or H.
- 2026-11-29, eighth pass: §7g. Lemma 20 (a dichotomy via Brendle–Löwe
  measurability) and Proposition 21 (counting). A false Turing form of the
  pointed-subtree lemma is recorded. Question 22 (Cohen model) is open.
- 2026-11-29, ninth pass: §7h. Question 22 shown to be off the
  conjecture's path, by Corollary 9. Theorem 23 is the conservativity
  reformulation. Next test model: Kanovei–Lyubetsky Jensen products.
- 2026-11-29, tenth pass: §7i. The Kanovei–Lyubetsky product models are
  ruled out (Proposition 24: finite support adds Cohen reals). The next
  test is the countable-support iteration of Jensen-type forcing.
- 2026-11-29, eleventh pass: §7j. Proposition 25 (rigidity breaks
  Schilhan's homogeneity step) and Observation 26 (CH-implying chain
  statements are at least `Π¹₄`). The Jensen iteration is still open.
- 2026-11-29 (twelfth pass, §7k): Prop 27 (W₁, W₂ have the same chains)
  and Prop 28 (a Σ¹₄ separation) assume the iterated uniqueness (U) and
  the max-degree fact; both are [expected], not checked. Observation 29 is
  heuristic. Lemma C and Conjecture 30 are open. No script.
- 2026-11-29 (thirteenth pass, §7l): Lemma C proved for the canonical
  relativised construction (induction on levels). Prop 31 (height gap)
  and Prop 32 (local decoding gives a Σ¹₃ separation) are paper results;
  Prop 32 assumes (U). Question 33 is open. No script.
- 2026-11-29 (fourteenth pass, §7m): the max-degree fact reduced to
  linearity of degrees [expected]. The local-decoding definition was
  corrected: totality must come at bounded height, otherwise it costs a
  quantifier. Prop 34 (a.d. coding decodes locally) and Prop 35 (the
  natural Jensen recursion is Σ₂) are paper results. Conjecture 36 and
  Question 37 are open. No script.
- 2026-11-29 (fifteenth pass, §7n): logic correction. A Σ¹₃ *separation*
  of W from a ¬CH universe is not evidence for a counterexample; only
  agreement statements decide. Q37 withdrawn. Prop 38 combines checked
  theorems (Ikegami Thm 1.2 + Brendle–Löwe; Schilhan Cor 3.5). Question
  39 is open. No script.
- 2026-11-29 (frozen pass 1, §7o): Theorem 41 (the conjecture ⇐ the
  iterated Mansfield–Solovay Lemma M_λ for countable λ) and Prop 42 (M_n
  for finite n) are new paper proofs. They are not refereed and should be
  in the referee brief. Continuous reading and the density of
  iterated perfect sets are cited from Schilhan Fact 2.6 [checked earlier]
  but not re-derived. M_ω is open. No script.
- 2026-11-29 (frozen pass 2, §7p): M_ω is split by the size of L[r].
  Case (a) ℵ₂^{L[r]} < ω₁ is proved (Prop 43, by genuine genericity).
  Case (b) ω₁^{L[r]} = ω₁ reduces to analytic sets (A_λ) and then to
  countable stabilisation of the derivative (Props 44, 45). Gaps (G1)
  stabilisation and (G2) the mixed case are open. Paper only.
- 2026-11-29 (frozen pass 3, §7q–§7r): Mansfield-criterion derivative on
  trees in L[r] (Lemmas 47–49) was intended to give M_λ for all countable λ
  (Thm 50, sketch), close G1 and G2 and yield the conjecture through
  Thm 41, Thm 16 and Schilhan Cor 3.5. This historical claim is superseded
  by the J1 status below; §7r lists the
  five checks in order of risk. Research stopped here per the agreed
  stopping rule.
- 2026-11-30: J1 finds Lemma 49 false as stated, an invalid general limit
  representation justification, and missing uniform fusion data. Theorem 50
  and the headline conjecture are not established by this proof. Conditional
  reductions remain separate review targets. Status annotations only; no
  proof repair, new audit, or Jensen work.
