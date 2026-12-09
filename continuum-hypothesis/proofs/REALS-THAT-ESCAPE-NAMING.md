# The reals that escape naming

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](README.md).

Written 2026-11-29. The question: can anything be said about the reals
we do *not* name? This note treats the set of escapees, at each level of
the naming ladder, as an object in its own right: its size, its perfect
subsets, its measure and category, how definable it is, how it sits
relative to Cohen and random reals, and what it says about CH.

Builds on `CH-AS-COMPRESSION.md` (PR #54: `Λ_k`, Theorem 2 `Λ_1 = ℝ∩L`,
Theorem 4 under PD, Corollary 9), `FREILING-DARTS-AS-NAMING.md` (PR #52:
Theorem 3, the level-2 dart game) and `CH-PRICE-BOTH-SIDES.md` (PR #53:
CH is `Σ²₁`). Those threads are still running, so nothing here edits their
files. Status is tracked in `REALS-THAT-ESCAPE-NAMING-CHECKLIST.md`.

Tags as elsewhere: **[classical]** standard, cited from memory; **[lit]**
from a named source, recalled not re-read; **[paper]** argued here, not
independently checked; **[expected]** believed, not checked; **[open]**.

## 0. In plain language

- **The escapees are all or nothing (Theorem 1, ZFC).** At every level of
  naming, the unnamed reals are either *no reals at all*, or a set that
  contains a perfect set, has the size of the continuum, has full outer
  measure and is non-meagre in every interval. There is nothing in between.
  The reason is one line: the named reals are closed under joins and
  under "constructible from", so if `e` escapes then so does every real
  that computes `e`.
- **So the escapees never carry a CH counterexample.** An uncountable set
  without a perfect subset is the shape a CH failure "for definable sets"
  would take. The escapee set never has that shape. The named set can:
  in `L[c]` it is `ℝ∩L`, uncountable and with no perfect subset. All the
  CH information sits on the *named* side.
- **Unnamed is not random (Proposition 3).** The escapees always include
  reals that lie in a simple closed null nowhere-dense set, such as
  `0 ⊕ e`. So escaping naming is not a randomness or genericity property.
  It is a degree property: a set closed upward under computation.
- **Measure is not automatic (§4).** Full *outer* measure is a ZFC theorem,
  the infinite form of Kolmogorov counting. Full *measure* is not. After
  one Sacks real over `L`, the escapees are `ℝ \ L`, a non-measurable set.
  After a random real they are comeagre but non-measurable. After a Cohen
  real they are co-null and comeagre. CH holds in all three.
- **CH is exactly "one key of size `ω₁` kills every escapee" (§3).** Allow
  a parameter (a key) in the names. With no key, killing the level-1
  escapees is `V = L` for reals. With a real key it is `∃r (ℝ ⊆ L[r])`.
  With a key `A ⊆ ω₁` it is exactly CH. These three rows are exactly the
  three dart games of PR #52 (`DA_2`, `DA_2(bold)`, Freiling's AX), and
  the open conjecture of PR #54 says a `Π¹₃` route to CH must reach the
  middle row.
- **You can point at an escapee only from one level up, and sometimes
  never (§5).** The level-`k` escapees are definable at the next level,
  and not at level 1 itself. But after any homogeneous forcing over `L`
  (Cohen, random, Sacks), *no* escapee is definable from ordinals at all.
  Berry's "least unnamed real" has no foothold there at any level.

| universe | CH | `E_1` | `E` (all projective levels) | measure of `E_1` | category of `E_1` |
|---|---|---|---|---|---|
| `L` | yes | `∅` | `∅` | — | — |
| `L[c]`, one Cohen real | yes | `ℝ\L` | `ℝ\L` | co-null | comeagre |
| `L[r]`, one random real | yes | `ℝ\L` | `ℝ\L` | non-measurable | comeagre |
| `L[s]`, one Sacks real | yes | `ℝ\L` | `ℝ\L` | non-measurable | no BP [expected] |
| `W_S`, `ω₁` Sacks reals | yes | `ℝ\L` | `ℝ\L` [expected] | non-measurable | no BP [expected] |
| `L` + `ℵ₂` Cohen reals | no | `ℝ\L` | `ℝ\L` | co-null | comeagre |
| `L[a]`, Jensen's real | yes | `ℝ\L` | `∅` (level 2) | non-measurable [expected] | ? |
| `L[0#]` | yes | co-countable | `∅` (level 2) | co-null | comeagre |
| PD | either | co-countable | co-countable | co-null | comeagre |

## 1. Naming notions and their escapees

A *naming notion* is a set `Λ ⊆ ℝ` of named reals. Its *escapees* are
`E = ℝ \ Λ`. The cases used here:

- `Λ_k` and `Λ_k(r)` from PR #54: reals with a `Σ_k` definition over
  `H = H(ω₁)` from one countable ordinal (and the real `r`). Write
  `E_k = ℝ \ Λ_k`, `E_k(r) = ℝ \ Λ_k(r)`, and `E = ⋂_k E_k`.
- `Λ_1(A) = ℝ ∩ L[A]` for any set `A`, in particular `A ⊆ ω₁`. For a real
  `A` this agrees with PR #54 Theorem 2.
- `Λ_OD = ℝ ∩ OD`, the ordinal-definable reals, with escapees `E_OD`.
- Any notion of the Rayo kind, where a real is named if it is the unique
  real satisfying some formula (first or second order) over the universe.

Call `Λ` an *L-ideal* if `x, y ∈ Λ` implies `x ⊕ y ∈ Λ`, and `x ∈ Λ`,
`y ∈ L[x]` implies `y ∈ Λ`. An L-ideal is in particular closed downward
under Turing reducibility and under finite changes.

**Lemma 0** [paper]. Every naming notion above is an L-ideal.

*Proof.* For `Λ_k` with `k ≥ 1`: let `x` be named by `(φ, α)`. If
`y ∈ L[x]`, then `y` is the `ξ`-th real of `L[x]` in its canonical order,
for some `ξ < ω₁^{L[x]} ≤ ω₁`. The reals of each `L_γ[x]` form an initial
segment of that order, and every real of `L[x]` appears at a countable
level. So

```
ψ(y, ⟨α, ξ⟩) := ∃x ( φ(x, α) ∧ ∃γ ∃M ( M = L_γ[x] ∧ y is the ξ-th real of M ) )
```

names `y`. It is `Σ_k` over `H`, since `M = L_γ[x]` is `Δ_1` there and
`⟨α, ξ⟩` is Gödel pairing. For the join, `∃x ∃y (φ(x, α) ∧ φ'(y, β) ∧
z = x ⊕ y)` names `z` from `⟨α, β⟩`. The same proof works with a real
parameter. `ℝ ∩ L[A]` and `ℝ ∩ OD` are closed under both operations
directly. For Rayo-style naming, a definition of `y` from the defined
`x` composes with the definition of `x`. ∎

So *escapee sets are closed upward*: if `e ∈ E` and `e ∈ L[y]` (for
instance `e ≤_T y`), then `y ∈ E`.

## 2. The dichotomy

**Theorem 1** [paper, ZFC]. Let `Λ` be an L-ideal (in fact a Turing ideal
closed under finite changes suffices) and `E = ℝ \ Λ`. Then either
`E = ∅`, or all of the following hold:

1. `E` contains a perfect set. So `|E| = 2^ℵ₀`.
2. `E` has outer measure 1, and `Λ` has inner measure 0.
3. `E` is non-meagre in every open set.
4. `E` is Lebesgue measurable iff it is co-null, and has the Baire
   property iff it is comeagre.

*Proof.* Fix `e ∈ E`, viewed in `2^ω`.

1. For every `y`, `e ≤_T e ⊕ y`, so `e ⊕ y ∈ E`. The set
   `{e ⊕ y : y ∈ 2^ω} = {z : z(2n) = e(n) for all n}` is closed and
   homeomorphic to `2^ω`.
2. Let `T(x) = x Δ e` (bitwise XOR). It is a measure-preserving
   homeomorphism of `2^ω`. If `y ∈ Λ` and `T(y) ∈ Λ`, then
   `e = y Δ T(y) ≤_T y ⊕ T(y) ∈ Λ`, which is impossible. So `Λ` and `T(Λ)`
   are disjoint, and their inner measures are equal, so
   `μ_*(Λ) ≤ 1/2`. Now `Λ` is invariant under the countable group `G` of
   finite changes. If `K ⊆ Λ` is a measurable kernel, then `⋃_{g∈G} gK` is
   a `G`-invariant measurable subset of `Λ` of the same measure, and a
   `G`-invariant measurable set has measure 0 or 1 (Kolmogorov 0-1 law)
   **[classical]**. So `μ_*(Λ) = 0` and `μ^*(E) = 1`.
3. Suppose `E ∩ U` is meagre for a basic open `U = [s]`. Finite changes
   carry `[s]` onto every `[t]` with `|t| = |s|`, and `E` is invariant, so
   `E` is meagre in every `[t]`, so meagre. Then `Λ` and `T(Λ)` are both
   comeagre, so they meet, which is impossible.
4. If `E` is measurable then so is `Λ`, with measure `μ_*(Λ) = 0`. If `E`
   has the Baire property then so does `Λ`. By 3, `Λ` is comeagre in no
   open set, so it is meagre. ∎

So `ℝ` always splits into a named part of size at most `ℵ₁` (for the
notions `Λ_k`, `Λ_k(r)` and `ℝ ∩ L[A]` with `A ⊆ ω₁`) and an escapee part
that is empty or fat. The fat side has the perfect set property in the
strongest possible way. Any CH pathology must live on the named side.

**The named side at level 1** [lit]. Groszek and Slaman (1998, *A basis
theorem for perfect sets*) prove that if some real is not constructible,
every perfect set has a non-constructible element. So `Λ_1 = ℝ ∩ L`
either is all of `ℝ` or contains no perfect set. In `L[c]` it is an
uncountable set with no perfect subset, of size `ℵ₁ = 2^ℵ₀`. In `L` plus
`ℵ₂` Cohen reals it is a set of size `ℵ₁ < 2^ℵ₀`. Level 1 thus has a
clean two-sided picture: **thin named reals, fat escapees.**

**Question 1** [open]. Is the same true at level `k ≥ 2`: if `E_k ≠ ∅`,
must `Λ_k` contain no perfect set? It holds under PD (where `Λ_k` is
countable) and after homogeneous forcing over `L` (§5, where
`Λ_k = Λ_1`). A perfect `P ⊆ Λ_k` with code `p` gives `ℝ ⊆ Λ_m` as soon as
`p ∈ Λ_m`, because every real is computable from `p` and a member of `P`.
The gap is a perfect subset whose code is not named. The relativised
Groszek–Slaman theorem for the inner model `HOD` would at least give
`ℝ ⊆ HOD` **[expected]**.

## 3. Unnamed is not random

**Proposition 3** [paper]. If `E ≠ ∅` then `E` meets the recursive closed
null nowhere-dense set `N = {z : z(2n) = 0 for all n}`. In fact `E ∩ N`
contains a homeomorphic copy of `E`. So for every inner model `M`, `E` is
not contained in the reals random over `M`, nor in the reals Cohen over
`M`, nor even in the weakly 1-generic or Martin-Löf random reals.

*Proof.* `y ↦ 0 ⊕ y` maps `E` into `E ∩ N`, since `y ≤_T 0 ⊕ y`. A real in
`N` lies in a closed null nowhere-dense set with a recursive code. ∎

So the informal answer "they behave like random strings" needs care.
Randomness and genericity are *measure-one or comeagre properties that
are not upward closed*. Escaping naming *is* upward closed, and it is not
always measure one (§4). The right finite shadow is Kolmogorov counting:
most strings of length `n` are incompressible, and in ZFC the escapees
have *outer* measure 1 (Theorem 1.2). Upgrading outer measure to measure
needs the named set to be null.

## 4. Keys, and where CH lives

Allow a key `K` in the names, at level 1: the named reals are
`ℝ ∩ L[K]`, and the escapees are `E_1(K) = ℝ \ L[K]`.

**Theorem 2** [classical]. CH holds iff there is `A ⊆ ω₁` with
`ℝ ⊆ L[A]`, that is, iff some key `A ⊆ ω₁` leaves no escapees.

*Proof.* If CH holds, list the reals as `⟨x_α : α < ω₁⟩` and let
`A = {ω·α + n : n ∈ x_α}`. Conversely, if `x ∈ L[A]` is a real, a
countable elementary hull of a level `L_θ[A]` containing `x` collapses to
`L_θ̄[A ∩ δ]` with `θ̄, δ < ω₁`, because the collapse of `A ⊆ ω₁` is an
initial segment. So `ℝ ∩ L[A] ⊆ ⋃_{θ̄, δ < ω₁} L_θ̄[A ∩ δ]`, a union of
`ℵ₁` countable sets. ∎

This gives an escape ladder of keys. Each row is "the escapees for that
kind of key are never all killed":

| key allowed | escapees survive every key iff | dart game (PR #52) | complexity |
|---|---|---|---|
| none | `ℝ ⊄ L` | `DA_2` (Theorem 3.1 there) | `Σ¹₃` |
| a real `r` | `∀r (ℝ ⊄ L[r])` | `DA_2(bold)` (Theorem 3.2) | `Π¹₄` |
| `A ⊆ ω₁` | ¬CH (Theorem 2) | Freiling's AX | `Π²₁` |

So Freiling's three games are three rungs of one escape ladder. Define the
*key rank* of a universe as the first row whose escapees can be killed:
`0` in `L`; a real in `L[c]`, `L[a]` and `L[0#]`; `ω₁` in `W_S` (no real
constructs all reals, PR #54 §7a); `∞` when CH fails. If every real has a
sharp, `ℝ ∩ L[r]` is countable for every `r`, so the key rank is `ω₁` or
`∞`: **large cardinals never decide CH, but they do decide that a real key
is not enough.**

**PR #54's conjecture in this language.** If a `Π¹₃` sentence implies CH
(key rank at most `ω₁`), it implies key rank at most a real. Corollary 9 of
PR #54 already says a `Π¹₃` route to CH makes every `E_1(r)` free of Cohen
and random reals over `L[r]`.

**Escapees and cardinal invariants** [paper, from Theorem 1]. Every naming
notion above has at most `ℵ₁` names. Let `non(N)` and `non(M)` be the least
sizes of a non-null and a non-meagre set.

- If `non(N) > ℵ₁`, then for *every* naming notion with at most `ℵ₁`
  named reals, the escapees are co-null. Likewise `non(M) > ℵ₁` makes
  them comeagre. `MA_{ℵ₁}` gives both **[classical]**.
- If some such named set is non-null, then `non(N) = ℵ₁`.

So there is a strength ladder on the ¬CH side as well: ¬CH says every
`ℵ₁`-sized naming leaves escapees, and `non(N) > ℵ₁` says every one leaves
a co-null set of escapees.

### Regularity of the level-1 escapees

By Theorem 1.4, `E_1(r)` is measurable iff `ℝ ∩ L[r]` is null, and has the
Baire property iff `ℝ ∩ L[r]` is meagre. Generic reals over `L[r]` move
these.

- A Cohen real over `L[r]` makes `ℝ ∩ L[r]` null and meagre
  **[classical]**. So `E_1(r)` is co-null and comeagre.
- A random real over `L[r]` makes `ℝ ∩ L[r]` meagre, and random forcing
  preserves positive outer measure, so `ℝ ∩ L[r]` stays non-null
  **[classical]**. In `L[r_0]`, `r_0` random over `L`, the escapees are
  comeagre and non-measurable.
- Forcing with the Sacks property, such as Sacks forcing and its
  countable-support iterations, covers each new null set by a null set
  coded in the ground model **[classical]**. So `ℝ ∩ L` stays non-null,
  and in `L[s]` and `W_S` the escapees are non-measurable. I recall, but
  have not checked, that Sacks forcing also preserves non-meagre sets
  (Bartoszyński–Judah, preservation of `⊑^Cohen`) **[expected]**.
- Jensen forcing is a ccc sub-forcing of Sacks forcing built by fusion.
  I expect it has the Sacks property, so `ℝ ∩ L` is non-null in `L[a]`
  **[expected]**.

**Question 2** [open]. Is there a CH universe in which `ℝ ∩ L` is null but
not meagre? This is the one cell of the fingerprint with no example yet.
The obvious forcings that make ground reals null (Cohen, amoeba,
localization) also make them meagre.

## 5. Pointing at an escapee: Berry and Tarski made exact

**Proposition 4** [paper]. (a) `E_k` is `Π_{k+1}` over `H`, that is
lightface `Π¹_{k+2}`. (b) If `E_1 ≠ ∅`, then `E_1` is not lightface
`Σ¹₂`. (c) More generally, if every non-empty lightface `Σ_k`-over-`H` set
of reals has a member with a level-`k` name, then `E_k` is not lightface
`Σ_k` over `H` unless it is empty. Under PD this hypothesis holds for odd
`k`.

*Proof.* (a) "`x` has a level-`k` name" is `∃α ∃m` of a `Σ_k ∧ Π_k`
formula (the `m`-th formula holds of `x`, and of nothing else). (b)
Shoenfield's basis theorem: a non-empty `Σ¹₂` set has a constructible
member **[classical]**, and constructible reals are in `Λ_1`. (c) The
same argument. For odd `k`, `Σ_k` over `H` is `Σ¹_{k+1}` with `k+1` even,
and under PD a non-empty `Σ¹_{2n}` set has a `Δ¹_{2n}` member
**[classical: Moschovakis]**. A `Δ¹_{2n}` real is the unique solution of a
`Δ_{2n−1}` formula over `H`, so it has a level-`k` name. ∎

So the escapees are definable exactly one level up, as the informal answer
said, and not at their own level. The *Berry layer* `B_k = Λ_{k+1} \ Λ_k`
holds the escapees that can be pointed at from one level up. In `L[0#]`,
`B_1 = ℝ \ L` and `0#` is in it, as a `Π¹₂` singleton. Under PD every
`B_k` is countable, and I expect each is non-empty **[expected]**.

**Proposition 5** [paper, classical ingredients]. Let `V = L[G]` with `G`
generic over `L` for a cone-homogeneous forcing `P ∈ L`: Cohen or random
forcing (any number of reals), Sacks forcing, or products of these. Then
`ℝ ∩ OD = ℝ ∩ L`. So `E_1 = E_k = E = E_OD = ℝ \ L` for every `k`, and every
Berry layer is empty.

*Proof.* For cone-homogeneous `P` definable in `L`, every OD set of
ordinals of `L[G]` is in `L` **[classical]**. Sacks forcing is
cone-homogeneous, since the cone below a perfect tree `p` is isomorphic to
the whole forcing via the canonical homeomorphism `[p] ≅ 2^ω`. ∎

There, the escapees are frozen. No definition from ordinals, at any
level, picks out a single escapee. Yet by Theorem 1 they form a perfect,
full-outer-measure set of size continuum. This is the precise version of
"you can't point at one": in these universes you cannot do it *at all*.
Whether `W_S` behaves the same way depends on the homogeneity of the
countable-support Sacks iteration, which I have not checked
**[expected]**.

## 6. Corrections to the informal answer

- "Removing countably many reals leaves a set of measure 1 that is also
  comeagre." This is right when the named set is countable (under PD, or
  `Λ_1` in `L[0#]`). In general the named set has `ℵ₁` members and can be
  non-null (`L[s]`) or non-meagre, so the escapees need not be measure 1.
  What is always true is outer measure 1 and non-meagre (Theorem 1).
- "They behave like random strings." Not in the sense of randomness or
  genericity (Proposition 3). They form an upward-closed degree class.
- "Under large cardinals it's almost all of ℝ." True for projective naming
  (PR #54 Theorem 4: `Λ` is countable). False for OD naming:
  `V = HOD` is consistent with all the usual large cardinals
  **[classical]**, and then `E_OD = ∅`. Large cardinals push the escapees
  up the ladder, not out of existence.
- "The set of unnamed reals can't be defined in the same language." Right
  at level 1 (Proposition 4b) and at the levels where a basis theorem
  holds. After homogeneous forcing even a definition one level up
  does not name any *member* (Proposition 5).

## 7. Next attack: the meagre axis, and the Laver model

Corollary 9 of PR #54 rules out Cohen and random reals over every `L[r]`
for a `Π¹₃` route to CH. The escapee picture adds an axis that Corollary 9
does not touch: whether `ℝ ∩ L[r]` is **meagre**, that is, whether the
escapees `E_1(r)` are comeagre. A dominating real over `L[r]` makes
`ℝ ∩ L[r]` meagre, and forcings with dominating reals need not add Cohen
or random reals.

**Conjecture R** (false as stated, see §8a; corrected to R′). If `σ` is `Π¹₃` and ZFC + `σ` ⊢ CH, then ZFC + `σ` ⊢ "for
every real `r`, `ℝ ∩ L[r]` is non-meagre". Equivalently, no escape set
`E_1(r)` has the Baire property.

"`ℝ ∩ L[r]` is meagre" is `Σ¹₃(r)`, so Conjecture R is a statement about
`Π¹₃` theories, of the same kind as PR #54's Theorem 5.

**The test model.** `W_L = L^{Lav_{ω₁}}`, the countable-support iteration
of Laver forcing of length `ω₁` over `L`. Expected facts, to be checked:
CH holds; the Laver property holds, so no real is Cohen or random over any
`L[r]` (the Laver property kills both); each `L[G_δ]` is dominated by the
next Laver real, so every `ℝ ∩ L[r]` is meagre; and no real constructs all
reals. So `W_L` passes every test of Corollary 9, has key rank `ω₁`, and
has comeagre escapees everywhere. It is a counterexample to Conjecture R,
and hence a candidate counterexample to PR #54's conjecture, exactly when
some `Π¹₃` sentence true in `W_L` implies CH.

Steps, in order:

1. Check the four expected facts about `W_L` against Bartoszyński–Judah
   (Laver property and its preservation) and Laver's original paper.
2. Test the Schilhan-style question for Laver: do `L^{Lav_{ω₁}}` and
   `L^{Lav_{ω₂}}` agree on `Σ¹₃` sentences? Schilhan's Sacks argument uses
   that Sacks degrees form a chain. Laver degrees should not (I recall
   that products of Laver reals behave badly, but have not checked), so
   the first sub-step is to find what replaces the chain.
3. If the answer to 2 is no, take the separating `Π¹₃` sentence and test
   whether it implies CH. That would refute Conjecture R and give the
   first test model outside the Sacks family.
4. If the answer is yes, prove Conjecture R by transfer: from
   `W ⊨ σ` with `ℝ ∩ L[r]` meagre, build a Laver-type generic over `L[r]`
   inside `W` and run Theorem 8 of PR #54 with an iteration in place of a
   product.

Smaller items: Question 1 (thin named sets at level `k ≥ 2`); Question 2
(null but not meagre); the homogeneity of `W_S` for Proposition 5; and
the non-emptiness of the Berry layers under PD.

## 8. Second pass: the Laver model, facts settled and a correction

Written 2026-11-29, midday. Notation: `Lav_ρ` is the countable-support
iteration of Laver forcing of length `ρ`, computed in `L`; `G` is generic
for `Lav_{ω₂}`; `ℓ_δ` is the `δ`-th Laver real; `W₁ = L[G_{ω₁}]` and
`W₂ = L[G_{ω₂}]`. **Pass budget: this pass and two more, then write up and
stop.** The frozen list of deciding items is in the checklist file.

### 8a. Correction: Conjecture R is false as stated

With a real parameter it fails at once. Let `ℓ` be Laver over `L` and
`σ(ℓ) = ∀x (x ∈ L[ℓ])`. This is `Π¹₃(ℓ)` and implies CH. In the
countermodel `L[ℓ]`, `ℓ` dominates `ω^ω ∩ L`, so `ℝ ∩ L` is meagre there;
that already refutes the parameter version. The sentence `σ(ℓ)` alone does
not entail the meagreness (with a constructible parameter it holds in `L`,
where `ℝ ∩ L` is non-meagre). To get a sentence that does, conjoin
"`ℓ` dominates `ω^ω ∩ L`", a `Π¹₂(ℓ)` fact; the conjunction is still
`Π¹₃(ℓ)` and proves both CH and that `ℝ ∩ L` is meagre. *(Wording fixed
after Codex J7, item 5a.)* The same holds for any dominating `Π¹₂` singleton, if one exists
in the lightface case. The meagre axis says nothing once one real
constructs all reals, because then no further test is needed.

**Conjecture R′ (corrected)** [open]. If `σ` is `Π¹₃` and ZFC + `σ` ⊢ CH,
then ZFC + `σ` ⊢ `∃r (ℝ ⊆ L[r]) ∨ ∀r (ℝ ∩ L[r] is non-meagre)`.

R′ follows from PR #54's conjecture, so it is a weaker target. Its use is
that it names the new test: a model with key rank `ω₁` (no real constructs
all reals) in which every `ℝ ∩ L[r]` is meagre. `W₁` is that model.

### 8b. The basic facts about `W₁`

**Proposition 6** [paper, classical ingredients].

1. `W₁ ⊨ CH`, `ω₁^{W₁} = ω₁^L`, and every real of `W₁` lies in some
   `L[G_δ]` with `δ < ω₁`.
2. No real of `W₁` is Cohen or random over any `L[r]`, `r ∈ W₁`.
3. For every real `r ∈ W₁`, `ω^ω ∩ L[r]` is dominated by a single real, so
   `ℝ ∩ L[r]` is meagre and `E_1(r)` is comeagre.
4. No real constructs all reals: key rank `ω₁`.
5. Every `Δ¹₂` and every `Σ¹₂` set is Laver-measurable, while some `Δ¹₂`
   set lacks the Baire property and some `Δ¹₂` set is not Lebesgue
   measurable.

*Proof.* 1. Proper iterands of size `ℵ₁` under CH, length `ω₁`
**[classical]**. 2. A real Cohen over `L[r]` meets every dense set of `L`,
so it is Cohen over `L`; likewise a real random over `L[r]` avoids every
null set coded in `L`. So it is enough to rule out Cohen and random reals
over `L`. Laver forcing has the Laver property and countable-support
iterations preserve it **[classical: Laver 1976; Shelah]**. The Laver
property rules out Cohen reals. It also rules out random reals: given
`x ∈ 2^ω`, apply it to `n ↦ x↾[n², (n+1)²)`, bounded by `2^{2n+1}`. A
ground slalom of width `2^n` captures it, and the set of `x` captured has
measure at most `∏_{n≥N} 2^{n−(2n+1)}`, which is 0 for every `N`. So `x` lies
in a null set coded in `L`. 3. `r ∈ L[G_δ]` for some `δ < ω₁`, and
`ℓ_δ` dominates `ω^ω ∩ L[G_δ]`. A set of functions dominated by one real is
meagre. 4. `ℓ_δ ∉ L[r]` for `r ∈ L[G_δ]`, because `ℓ_δ` dominates
`ω^ω ∩ L[r]`. 5. Brendle–Löwe 1999, Theorem 4.1: `Δ¹₂(Laver)` ⟺
`Σ¹₂(Laver)` ⟺ for every `a` there is a dominating real over `L[a]`
**[lit, statement read]**. Item 3 gives the right-hand side. By the
Judah–Shelah and Solovay characterisations (`Δ¹₂(C)` ⟺ a Cohen real over
every `L[a]`, `Δ¹₂(B)` ⟺ a random real over every `L[a]`), item 2 kills
both **[lit]**. ∎

So `W₁` passes items 1, 2 and 4 of PR #54's Corollary 9. It is the
mirror image of `W_S` on the regularity side: in `W_S` the escapees are
neither null nor meagre, and in `W₁` they are comeagre. I recall that
Laver forcing preserves positive outer measure (Judah–Shelah, in the
Borel-conjecture work), which would make `ℝ ∩ L` non-null in `W₁` and the
escapees non-measurable **[expected]**. That also gives the example
missing in Question 2's dual: a CH universe where `ℝ ∩ L` is meagre but not
null is already `L[r_0]` for a random `r_0`. Question 2 itself (null, not
meagre) is still open.

### 8c. The gate: product Sacks generics

Corollary 9 item 3 of PR #54 says a `Π¹₃` route to CH leaves no generic
for `S^{(ω)}` (a countable product of Sacks forcings) over any `L[r]`. If
`W₁` has one, `W₁` is ruled out at once and the Laver test is over.

Sacks forcing is `ω^ω`-bounding. So a Sacks-generic `x` over `L[r]` is a
real not in `L[r]` such that `L[r][x]` has no real unbounded over `L[r]`.
This gives a sufficient condition:

```
σ_dom := ∀r ∀x ( x ∈ L[r] ∨ ∃d ∈ L[r ⊕ x] (d dominates ω^ω ∩ L[r]) )      (Π¹₄)
```

"Every real that is new over `L[r]` constructs, with `r`, a dominating real
over `L[r]`." Under `σ_dom` there are no Sacks reals over any `L[r]`, so
item 3 holds.

*Complexity.* `x ∈ L[r]` is `Σ¹₂`. "`d` dominates `ω^ω ∩ L[r]`" is `Π¹₂`.
"`∃d ∈ L[r ⊕ x]`" adds a `Σ¹₂` clause and an existential, giving `Σ¹₃`. The
outer `∀r ∀x` gives `Π¹₄`. `σ_dom` is to the Laver model what `σ_lin`
(degrees form a chain) is to the Sacks model.

**Step for the next pass.** Decide `W₁ ⊨ σ_dom`. For a single Laver real
this is the statement that the Laver real has minimal constructibility
degree over the ground, or at least that every new real of `L[ℓ]`
constructs a dominating real. I recall minimality for Laver reals
(Groszek's work on tree forcings from ideals) but have not checked it.
For the iteration, the work is at limit stages of countable cofinality,
where new reals appear that no single `ℓ_δ` was added to build.

### 8d. Σ¹₃ agreement: what is settled and what is not

`W₁` and `W₂` both satisfy "a dominating real over every `L[a]`". By
Brendle–Löwe this is `Δ¹₂(Laver)`. By Ikegami's theorem for
strongly arboreal proper forcings (read in full for PR #54), this is
Σ¹₃-absoluteness for *one* Laver real **[lit, Laver case applied, not
re-checked]**. So `W₁ ≺_{Σ¹₃} W₁[ℓ]` for `ℓ` Laver over `W₁`.

That is not yet `W₁ ≡_{Σ¹₃} W₂`. The tail of `W₂` over `W₁` is a Laver
iteration of length `ω₂`. One-step absoluteness applies at a successor
stage only when that stage's own ground still has a dominating real over
every `L[a]`. The step from `W₁` to stage `ω₁ + 1` is covered (the same
stage-absorption argument works at `W₁`). Stage `ω₁ + 1` is the *first*
intermediate ground that needs an additional domination check: there
absorption into a strictly earlier stage no longer handles every
parameter, and whether `L[G_{ω₁+1}]` has a real dominating `L[ℓ_{ω₁}]` is
the same single-coordinate obstruction as PR #54 Prop 25. It is not a
complete list: later successor grounds may need their own checks. At
limits the two cofinalities differ. At a limit of uncountable cofinality,
each real witness appears before the limit by properness, and Shoenfield
transfers its `Π¹₂` matrix, so a coherent chain of earlier Σ¹₃ agreements
passes to the limit. Limits of countable cofinality can add reals that
are in no earlier stage and need a separate argument, the analogue of
PR #54's open sub-lemma (b). So the Σ¹₃ question for Laver reduces to the
same kind of gaps as for the Jensen iteration: successor grounds from
`ω₁ + 1` on, and countable-cofinality limits. *(Fixed after Codex J7,
item 6b.)*

*Which model.* Everything in §8 is about the length-`ω₁` iteration
`W₁ = L^{Lav_{ω₁}}`, where CH holds. The usual "Laver model" of the
Borel-conjecture literature is the length-`ω₂` iteration `W₂`, where
`2^ℵ₀ = ℵ₂`. `W₂` enters only as the ¬CH partner in §8d.

## 8e. Third pass: the gate reduces to one degree lemma

Written 2026-11-29, early afternoon. Pass 2 of 3.

**One step is settled** [lit]. Groszek 1987 (*Combinatorics on ideals and
forcing with trees*, JSL 52, Theorem 7, as cited and used in Switzer,
arXiv 1801.06497, §3.4, in the proof of Theorem 3.5 of the current PDF;
Switzer's ground `W` is arbitrary. *Citation corrected after Codex J7,
item 1a; the earlier "Theorem 3.15" is an observation about localization
forcing. Groszek itself is still read only through Switzer.*): if `ℓ` is Laver over a ground `W` and
`x ∈ W[ℓ] \ W` is a real, then `ℓ ∈ W[x]`. So over the full ground, every
new real constructs the dominating real. Applied stage by stage:

**Proposition 7** [paper, from Groszek]. For `δ < ω₁` and a real
`x ∈ L[G_{δ+1}] \ L[G_δ]`, `ℓ_δ ∈ L[G_δ][x]`. So `L[G_δ][x]` contains a real
dominating `ω^ω ∩ L[G_δ]`.

This is `σ_dom` for the stage models `L[G_δ]` and successor stages. It
does not give `σ_dom` for an arbitrary `L[r]`, for two reasons. First,
`L[r]` need not be a stage model. Second, the minimality is relative to
`L[G_δ][x]`, not to `L[r ⊕ x]`. A real `x` could, in principle, be Sacks
over `L` while `L[G_δ][x]` still builds `ℓ_δ`.

**The degree lemma.** Both gaps close under the Laver analogue of the
fact R used for `W_S` in PR #54 §7a:

> **(R_Lav)** The constructibility degrees of reals in `W₁` are exactly the
> degrees of the `G_δ`, `δ < ω₁`, in order.

**Proposition 8** [paper, conditional on R_Lav]. Assume R_Lav. Then

1. `W₁ ⊨ σ_lin`: the degrees form a chain, so `W₁` has no `Q × Q`-generic
   over any `L[r]` for any `Q` adding a real. In particular Corollary 9
   item 3 holds, and `W₁` passes all four tests;
2. `W₁ ⊨ σ_dom`;
3. `W₁ ⊨ σ_count` (PR #54 Prop 11), so a `Π¹₅` sentence true in `W₁`
   implies CH, exactly as for `W_S`.

*Proof.* 1. Mutually generic extensions of `L[r]` meet in `L[r]`, which
gives two incomparable degrees above `[r]`. 2. Under R_Lav, `L[r] = L[G_δ]`
and `L[r ⊕ x] = L[G_ε]` for some `ε > δ` when `x ∉ L[r]`. Then
`ℓ_δ ∈ L[G_ε]` dominates `ω^ω ∩ L[r]`. 3. As in PR #54 Prop 11(b). ∎

So **under R_Lav, `W₁` is in exactly the position `W_S` was in before
Schilhan's theorem.** It passes every test in Corollary 9, satisfies the
same `Π¹₅` route to CH, and has key rank `ω₁`. What separates them is the
regularity of the escapees: comeagre in `W₁`, neither null nor meagre in
`W_S`.

**What R_Lav needs.** For Sacks, R is Baumgartner–Laver and Groszek. It
has two parts. (i) Each new real at a successor stage constructs the whole
generic so far, not just the last real. (ii) Each real new at a limit
stage constructs the generic sequence below that stage. For Laver,
Proposition 7 gives only `ℓ_δ ∈ L[G_δ][x]`. So (i) needs one more fact:

> **(Code)** If `ℓ` is Laver over `W = L[a]` for a real `a`, then
> `a ∈ L[ℓ]`.

With (Code) and Proposition 7, `L[x] ⊇ L[G_δ]` follows by induction for
successor stages. *The obstacle.* Coding `a` into `ℓ` needs a dense set of
Laver trees whose branches carry `a` in a pattern readable from the branch
alone. A Laver tree can confine its successor sets to any infinite set, so
no fixed partition of `ω` works. For instance, "parity of `ℓ(n)` is
`a(n)`" fails when every successor of a node is even. The coding has to be
relative, read from the growth of `ℓ`, for example comparing `ℓ(n+1)`
with a fast function of `ℓ(n)`. That is the job of the last pass.

## 8f. Last pass: where (Code) breaks, a weaker gate, and the stopping point

Written 2026-11-29, afternoon. Pass 3 of 3.

**Threshold codings cannot prove (Code).** Take a coding of the kind §8e
suggested. The bit `a(n)` is read from the branch by a fixed constructible
rule `D` that looks at finitely many values, for example "`a(n) = 1` iff
`ℓ(m+1) > g(ℓ(m))`" for an L-function `g`. To code a `0`, a condition
needs, below a node `t⌢w`, a successor at most `g(w)`. A Laver tree `p` in
`L[a]` can make `min succ_p(t⌢w) > h(w)` for any `h ∈ L[a]`. If `a` itself
dominates `ω^ω ∩ L`, as `a = ℓ_0` does at the first non-trivial stage,
then `p` can outgrow every L-function `g`, and the `0`-bits become
impossible below `p`. The same holds for any rule that compares
consecutive values against an L-bound **[paper]**. More uniformly, the
tree can be pruned so that each successor of a node ending in `w` exceeds
`h(w)`, with `h ∈ L[a]` eventually dominating every `g ∈ L`; then each
fixed `g` is beaten on every branch after finitely many positions, so the
`0`-bits fail eventually. *Scope (corrected after Codex J7, item 3).* This
is an obstruction for the displayed family of consecutive-value threshold
tests only. A decoder that reads finitely many values may use other tests
or choose its reading positions adaptively, and nothing here reduces all
such decoders to thresholds or classifies how a real can lie in `L[ℓ]`.
So this coding method leaves (Code) **unresolved**: neither (Code) nor its
negation follows. The earlier claim that (Code) "needs a global coding or
is false" is withdrawn. What the obstruction does show is why the
threshold version of the Sacks coding does not transfer to Laver: a
dominating ground real beats every constructible threshold.

**A weaker gate that suffices.** Corollary 9 item 3 needs only that no
real is Sacks over any `L[r]`. Sacks extensions are `ω^ω`-bounding, so it
is enough that

```
σ_unb := ∀r ∀x ( x ∈ L[r] ∨ ∃u ∈ L[r ⊕ x] (u is unbounded over ω^ω ∩ L[r]) )     (Π¹₄)
```

`σ_unb` follows from `σ_dom` and from R_Lav. Unlike R_Lav, it needs no
coding of earlier generics. Proposition 7 gives it for stage models at
successor stages. The remaining cases are an `L[r]` that is not a stage
model, and the reals that are new at limit stages.

### Where the Laver test stands

| item | status |
|---|---|
| F1: CH, no Cohen or random over any `L[r]`, every `ℝ∩L[r]` meagre, key rank `ω₁` | proved (Prop 6) |
| F2: `Δ¹₂(Laver)`; `Δ¹₂` BP and measurability fail | lit (Brendle–Löwe Thm 4.1) |
| F3: no Sacks-product generics (Cor 9 item 3) | **open**. It reduces to `σ_unb`, which holds at successor stage models (Prop 7, from Groszek Thm 7). R_Lav would give it together with `σ_lin`, but R_Lav needs (Code), and threshold codings fail; (Code) itself is unresolved (J7 item 3) |
| F4: `W₁ ≡_{Σ¹₃} W₂` | **open**. One-step Laver absoluteness holds (Ikegami, from F2). Uncountable-cofinality limits pass by witness capture. The gaps are successor grounds from `ω₁+1` on (the first, not the only, one needing a domination check) and countable-cofinality limits (J7 item 6b) |
| F5: separating sentence | not reached |

**Outcome at the stopping point.** `W₁` is a live candidate counterexample
to Conjecture R′ and to PR #54's conjecture. It has not been ruled out.
The lemma that decides whether it survives Corollary 9 is `σ_unb` in `W₁`.
The lemma that decides the conjecture there is a Laver version of
Schilhan's Σ¹₃ theorem.

**The first move for whoever picks this up** is to prove `σ_unb` at limit
stages. Let `λ < ω₁` be a limit and `x ∈ L[G_λ]` a real not in any earlier
`L[G_δ]`. Use countable-support fusion to find, below any condition, a
condition `q` and a continuous reading of `x` such that the reading
splits on cofinally many coordinates. Then extract from `x` a function
that is infinitely often above every `L[r]`-function. The Laver property
caps what `x` can guess and so works against this, while the dominating
coordinates `ℓ_δ` work for it. Fusion is where these meet.

**Cross-reference, added 2026-11-29 12:35.** The compression thread
(PR #54, `CH-AS-COMPRESSION.md` §6★, §7o–§7q, Lemma 49) now has a candidate
proof sketch of PR #54's conjecture, through an iterated Mansfield–Solovay
lemma. If it is right, R′ holds, and `W₁` is not a counterexample: then
the `Π¹₃` theory of `W₁` is consistent with ¬CH, because no real of `W₁`
constructs all reals. That serves the purpose of F4 without deciding
whether `W₁ ≡_{Σ¹₃} W₂`. The "live candidate" verdict above stands only until
that proof is checked. This note does not check it.

**J1 status update, 2026-11-30:** the current compression proof does not
establish Theorem 50 or exclude `W₁`. J1's literal Lemma 49 counterexample
does not have a strongly new first coordinate, so it does not prove `W₁`
is a counterexample to the conjecture either. The separate J7 questions
are not audited here. See dependency status.
