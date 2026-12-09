# Shelah's splitting forcing and nameable ultrafilters

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](README.md).

Written 2026-11-30. Follow-up to `SPLITTING-REAL-AND-ULTRAFILTERS.md`
(PR #76: Theorem A, Props 5–6, Theorem 7). Checklist:
`SPLITTING-FORCING-AND-ULTRAFILTERS-CHECKLIST.md` (frozen, three passes).
Background: `NUMEROSITY-AND-CH.md` §2.4 (Conjecture 11),
`DOMINATING-REAL-KILLS-ULTRAFILTERS.md`, `RANDOM-REAL-AND-ULTRAFILTERS.md`,
`NAMEABLE-ULTRAFILTER-CICHON.md`.

## Plain-language summary

PR #76 left one question: does a real that splits every set of `L[a]`
always destroy the nameable (`Δ¹₂(a)`) ultrafilters? It showed that a
splitter with a "flip" symmetry does, and that any counterexample must
be a *rigid* splitter. Shelah's splitting forcing is the natural place
to look for one. This note tests it in three steps.

1. **It survives the first filter.** Splitting forcing adds no Cohen,
   random or dominating real (Prop 1.2). The reason is short: Shelah
   proved it never adds a dominating real, and the extension is
   *minimal* (Spinas; Schilhan), while Cohen and random reals always come
   with a smaller universe in between. So none of our earlier kills
   apply, and splitting forcing really is a live candidate.
2. **Its generic real has no flip, at least below some conditions.**
   There is a condition `T` that forces the generic real to be "almost
   all ones" in every block. Two such reals always overlap, so no
   symmetry can turn the generic real into its own complement below `T`
   (Prop 2.4). The obvious symmetries of the forcing (flip some bits,
   permute positions) give a test that any nameable ultrafilter must
   pass (Lemma 2.2), and `T` passes it. So Theorem A does not apply
   directly. Other names *do* have flips below some conditions
   (Prop 2.5), but we could not show this happens below every condition.
3. **The proposed counterexample shape is dead, for every splitter.**
   PR #76's best guess for a counterexample was an old ultrafilter that
   survives "up to sets of density zero". Theorem B shows this can never
   happen once *any* real splits `L[a]`: blow each point of the splitter
   up into a long block, and the resulting set cuts every set of
   positive density into two pieces of positive density. The same works
   for every ideal that "lives on blocks" (Theorem B′). It does not work
   for the summable ideal `{A : Σ_{n∈A} 1/n < ∞}` (Prop 3.3), and
   splitting forcing does add the small hitting set that Theorem 7 asks
   for there (Prop 3.4). So the **summable ideal is the new target**.

**Verdict.** Splitting forcing is not ruled out, and not confirmed as a
counterexample. Questions (1) and (2) of the brief are answered as far
as above. Question (3) is answered **no** for density zero, in a
stronger form than asked (no splitter of any kind allows it). It is
open for the summable ideal. Conjecture 11 is untouched. Everything is
**[paper]**. Codex job J22 (report `reviews/reports/J22-splitting-forcing.md`,
PR 130) refereed it: 5 HOLDS, 4 FIX, 0 FAILS. All four FIXes are applied
in this file (2026-12-01) and marked *(Codex J22 …)* where they land. The
report's literature-priority item (Theorem B, summable ideal) is NOT
CHECKED and stays open.

Tags: **proved** (self-checked only), **source** (statement read),
**classical** (standard, recalled), **inference** (short deduction from
source statements), **open**.

## 0. Set-up and sources

`M = L[a]`. Notation as in PR #76 §0: `y △ z`, `y =* z`, "`x` splits
`M`", `U₀ = U ∩ M`, `Z` = density-zero ideal, `d̄` = upper density.

**Splitting forcing.** For `X ⊆ 2^{<ω}`, `X` *covers* `a ⊆ ω` if for every
`n ∈ a` and `i ∈ 2` some `s ∈ X` has `s(n) = i`. A tree `T ⊆ 2^{<ω}` is a
*splitting tree* if for every `t ∈ T`, `T↾t` covers a cofinite subset of
`ω`. `SP` is the set of splitting trees ordered by inclusion; `ẋ` is the
generic real, read as a subset of `ω` **[source: Schilhan, arXiv
2106.07511, Defs 1.1–1.2]**. Splitting trees were introduced by Spinas
to characterise analytic `ω`-splitting families: an analytic `A ⊆ 2^ω`
is `ω`-splitting iff it contains the branches of a splitting tree
**[source: Schilhan Thm 1.3, citing Spinas]**. In the notation of PR #76
Prop 6, "`ω`-splitting" is "`I_split`-positive", so `SP` is the forcing
of `I_split`-positive closed sets.

Facts used **[source, all as reported in Schilhan §1]**:

- (F1) `SP` is proper and `ω^ω`-bounding (Shelah).
- (F2) `SP` has continuous reading of names.
- (F3) `SP` adds a minimal real: for `G` generic, every real of `M[G]`
  is in `M` or constructs `x_G`.
- (F4) `SP` does not have the weak Sacks property below any condition
  (Schilhan, answering Laguzzi–Mildenberger–Stuber-Rousselle).

## 1. Pass 1: Cohen, random, dominating

**Lemma 1.1 (the generic splits). [proved]** `SP` forces that `ẋ` splits
every infinite `X ∈ M`.

*Proof.* Given `T`, `X`, `n` and `i`: pick `t ∈ T`. `T↾t` covers a
cofinite set, so it covers some `m ∈ X` with `m > n`. Take `s ∈ T↾t` with
`s(m) = i`; then `T↾s ≤ T` forces `ẋ(m) = i`. By density `ẋ` meets `X`
and avoids `X` above every `n`. ∎

**Proposition 1.2. [proved from F1, F3 and classical facts]** Let `G` be
`SP`-generic over `M`. Then `M[G]` contains no real Cohen over `M`, no
real random over `M`, and no real dominating `ω^ω ∩ M`. Also
`ω₁^{M[G]} = ω₁^M`.

*Proof.* Dominating: (F1). `ω₁`: properness. Cohen: suppose `c ∈ M[G]` is
Cohen over `M`. Split `c` into its even and odd parts. `c_odd` is Cohen
over `M[c_even]` (product lemma), so `c ∉ M[c_even]`, and `c_even ∉ M`.
By (F3), `c_even ∉ M` gives `x_G ∈ M[c_even]`, hence
`c ∈ M[G] = M[x_G] ⊆ M[c_even]`. Contradiction. Random: the same, using
the measure-preserving split of `2^ω` into two coordinates; `r_odd` is
random over `M[r_even]` **[classical: Fubini / product of random
algebras]**. ∎

**Remark 1.3. [inference]** Laver property plus `ω^ω`-bounding is the
Sacks property. So (F1) and (F4) say `SP` lacks the Laver property below
every condition. This is a reminder that `SP` is not Sacks forcing in
disguise, even though it is minimal and bounding.

**Consequence.** Every black box in PR #76 §0 is silent for `SP`, and
item 2 of PR #76 Prop 5 holds except possibly for "flip-symmetric
reals". `SP` over `L` is a genuine candidate for a counterexample.

## 2. Pass 2: symmetry

**Proposition 2.1 (automorphisms). [proved]** Let `Γ` be the group of
homeomorphisms of `2^ω` generated by the bit flips
`σ_A(y) = y △ A` (`A ⊆ ω`) and the coordinate permutations
`π̂(y) = y ∘ π⁻¹` (`π ∈ Sym(ω)`). Every `γ ∈ Γ ∩ M` maps splitting trees
(as bodies) to splitting trees, so it induces an automorphism of `SP` in
`M`, and the generic real of `γ[G]` is `γ(x_G)`.

*Proof.* `σ_A`: if `T↾t` covers `C`, then `σ_A(T)↾σ_A(t)` covers `C`
(the values at `n` are swapped when `n ∈ A`). `π̂`: a basic open set `[s]`
pulls back under `π̂` to the clopen set fixing the finitely many
coordinates `π⁻¹(i)`, `i < |s|`, which is a finite union of basic sets
`[t]`. If `[s]` meets `π̂[T]`, one such `[t]` meets `[T]`; `T↾t` covers a
cofinite `C`; so the image covers the cofinite set `π[C]`. ∎

**Lemma 2.2 (orbit test). [proved]** Let `φ(·, m)`, `m ∈ M`, be a
formula, `U̇` the name for the set it defines, and suppose `p` forces
**both** "`φ(·, m)` defines a nonprincipal ultrafilter `U̇`" **and**
`ẋ ∈ U̇`. Let `γ ∈ Γ ∩ M` with `p ∥ γ(p)`. *(Codex J22 item 4: the
earlier statement assumed only that `φ` defines an ultrafilter in the
particular `M[G]` and that `p` forces membership. That does not give the
ultrafilter axioms in every generic below `p`, and refining `p` to force
them can destroy compatibility with `γ`.)* Then some `r ≤ p`
forces `ẋ ∩ γ⁻¹(ẋ) ∈ U̇`; in particular this set is infinite. For
`γ = σ_A` this says `r ⊩ ω ∖ A ∈ U̇`.

*Proof.* Let `r ≤ p, γ(p)` and `H ∋ r` generic. `γ⁻¹[H] ∋ p` is generic,
with the same model `M[H]` and the same `U` (the definition uses only
`m`), and `U` is a nonprincipal ultrafilter there because `p ∈ H`. Its real is `γ⁻¹(x_H)`, so `γ⁻¹(x_H) ∈ U`; and `x_H ∈ U` since
`p ∈ H`. For `σ_A`, `x ∩ (x △ A) = x ∖ A ⊆ ω ∖ A`. ∎

**Corollary 2.3. [proved]** In the situation of Lemma 2.2, every
condition `p` that forces both "`φ(·, m)` defines a nonprincipal
ultrafilter `U̇`" and `ẋ ∈ U̇` (or `ẋ^c ∈ U̇`; the same proof works with
`ẋ^c` in place of `ẋ`) satisfies:

(a) `p ⊥ σ_{[k,∞)}(p)` for every `k` (no tail flip is compatible);

(b) for every `A ∈ M` with `p ∥ σ_A(p)`, some `r ≤ p` forces `A ∉ U̇`.

*Proof.* (a) Lemma 2.2 would put the finite set `k` in `U`. (b) is
Lemma 2.2 with `γ = σ_A`. (Note that (b) for `A` and for `ω ∖ A` gives
two different extensions of `p`, so it does not by itself give a
contradiction.) ∎

So (a) is the forcing form of "no flip symmetry for the generic real":
a definable ultrafilter needs a dense set of conditions that are
incompatible with all their tail flips. (This density is relative to a
cone that forces the ultrafilter assertion, or can be stated along the
actual generic; Codex J22 item 4.) The question is whether such
*rigid* conditions exist.

**Proposition 2.4 (rigid conditions exist). [proved]** Fix consecutive
intervals `I_j` with `|I_j| ≥ 3`. Let

    T = {y : |I_j ∖ y| ≤ 1 for all j}      ("at most one 0 per block").

(a) `T` is a splitting tree, and so is `c(T) = σ_ω(T)`.

(b) Any two branches of `T` meet in infinitely many points.

(c) For no `q, q' ≤ T` and no isomorphism `ι` of the cones (in `M` or
not) is `ẋ[ι G] =* ẋ[G]^c` for generic `G ∋ q`. The same holds for any
name `ẏ` such that **both** `q` and `q'` force `ẏ` into the same analytic
family coded in `M` whose members pairwise meet infinitely (it is enough
that `T` forces this), for cone maps `ι` giving two valid generic
evaluations; this covers the relevant ground isomorphisms. *(Codex J22
item 5: requiring only `q` to force membership is not enough. Two cones
deciding different single omissions in the first block, exchanged by
swapping those positions, with a name for the even numbers in one cone
and the odd numbers in the other, give a counterexample.)*

(d) Every `p ≤ T` satisfies Cor 2.3(a). For any `γ ∈ Γ`, no
finite-intersection contradiction arises from the direct overlap in
Lemma 2.2. This is only a necessary-condition observation: it is **not**
a sufficiency criterion for the existence of an ultrafilter (Codex J22
item 5).

*Proof.* (a) For `t ∈ T` and `n` in any block beyond the blocks touched
by `t`, both values at `n` occur above `t` (put the block's single 0 at
`n`, or elsewhere); these `n` form a cofinite set. *(Codex J22 item 5:
the earlier "for `n` beyond `|t|`" can fail in the partly read block if
`t` has already used that block's omission.)* (b) Two
branches each miss at most one point of `I_j`, and `|I_j| ≥ 3`. (c)
`ẋ[G]` and `ẋ[ιG]` are both branches of `T` (both generics contain
`T`), so they are not complements mod finite. For a general `ẏ`: "the
family is linked" is `Π¹₂` in the code, so it holds in the extension by
Shoenfield; since both `q` and `q'` force `ẏ` into the family, both
evaluations `ẏ[G]` and `ẏ[ιG]` lie in it, and the same argument
applies. (d) By (b), `x ∩ γ⁻¹(x)` is
infinite whenever both lie in `[T]`. ∎

So the answer to brief question (2), for the generic real, is **no**:
Theorem A cannot be applied to `(SP, ẋ)` below `T`. Note that below `T`
the complement `ẋ^c` has at most one point per block, so it lies in `Z`
(if `|I_j| → ∞`) and even in the summable ideal (if blocks grow
fast). This is exactly the "small hitting set" of PR #76 Theorem 7(b),
with `A = ω`.

**Proposition 2.5 (local flips for other names). [proved]** Let the
blocks come in pairs of equal size `|I_{2m}| = |I_{2m+1}| ≥ 2`, and

    P₂ = {y : for each m, exactly one of I_{2m}, I_{2m+1} contains a 0 of y,
              and it contains exactly one}.

Then `P₂` is a splitting tree. Let `J = {j : I_j ⊄ ẋ}` and
`Ẏ = ⋃_{j∈J} I_j`. The coordinate permutation `π_k` that swaps `I_{2m}`
with `I_{2m+1}` (in order) for all `m ≥ k` lies in `Γ`, fixes `P₂`, and
sends `Ẏ` to a set `=*` its complement.

*Proof.* Splitting: for `n ∈ I_{2m}`, put the pair's 0 at `n` (value 0) or
in `I_{2m+1}` (value 1). `π_k` preserves the defining condition. `J`
contains exactly one index of each pair, and `π_k` moves it to the other
index for `m ≥ k`, so `π_k(Ẏ) =* ω ∖ Ẏ`. ∎

So `(SP↾P₂, Ẏ)` has a flip *at the top*. Theorem A needs one below every
extension of `P₂`, and the proof above makes no claim about extensions.
*(Codex J22 item 6: an illustrative extension previously given here, "a
0 in an even block sits in its first half, a 0 in an odd block in its
second half", is not a splitting condition: it forbids an omission at
infinitely many coordinates, which are then fixed to 1. It is deleted.)*
Whether every extension has *some* flip for some name is **open**. We did not
find a condition rigid for every name.

**Open (Pass 2).** (i) Are the conditions that are rigid for `ẋ` dense
in `SP`? `T` and `c(T)` are, and one can build linked splitting
subtrees below both, but we have no general fusion argument. (ii) Is
there, below every condition, *some* name with a hereditary flip? A yes
would kill all `Δ¹₂(a)` ultrafilters after `SP` by Theorem A.

## 3. Pass 3: survival modulo an ideal

PR #76 Theorem 7 proposed a counterexample of the form
`F_I = {X : ∃A ∈ U₀ (A ∖ X ∈ I)}` with `I = Z`. The next theorem rules
this out after *any* splitting real, not just `SP`.

**Theorem B (density zero cannot be the twist). [proved]** Let `x ∈ V`
split `M`. Let `𝒜 ∈ M` be any family of sets of positive upper density
(for instance an `M`-ultrafilter `U₀` with `U₀ ∩ Z = ∅`). Then there is a
real `Y ∈ M[x]` such that `d̄(A ∩ Y) > 0` and `d̄(A ∖ Y) > 0` for every
`A ∈ 𝒜`. In particular `F_Z` is not an ultrafilter in `V`.

*Proof.* Fix in `M` intervals `I_j = [b_j, b_{j+1})` with
`b_{j-1}/b_j → 0`. Put `Y = ⋃_{j ∈ x} I_j`.

Let `A ∈ 𝒜` and fix a rational `0 < δ < d̄(A)`. Put

    W_A = {j : some m ∈ (b_j, b_{j+1}] has |A ∩ [b_j, m)| ≥ (δ/8) m}.

`W_A ∈ M`. *`W_A` is infinite:* there are arbitrarily large `m` with
`|A ∩ m| ≥ δm`. Take such `m ∈ (b_j, b_{j+1}]`. Then
`|A ∩ m| ≤ b_{j-1} + |A ∩ I_{j-1}| + |A ∩ [b_j, m)|`. Either the last
term is `≥ (δ/8)m`, and `j ∈ W_A`; or
`|A ∩ I_{j-1}| ≥ (7δ/8)m − b_{j-1} ≥ (7δ/8)b_j − b_{j-1} ≥ (δ/8)b_j`
for large `j`, and `j − 1 ∈ W_A` (witness `m = b_j`).

`x` splits `W_A`. For `j ∈ W_A ∩ x` with witness `m`,
`|A ∩ Y ∩ m| ≥ |A ∩ [b_j, m)| ≥ (δ/8)m`. So `d̄(A ∩ Y) ≥ δ/8`. The same for
`j ∈ W_A ∖ x` gives `d̄(A ∖ Y) ≥ δ/8`.

Finally, if `Y ∈ F_Z` there is `A ∈ U₀` with `A ∖ Y ∈ Z`, and if
`ω ∖ Y ∈ F_Z` there is `A ∈ U₀` with `A ∩ Y ∈ Z`. Both are excluded. ∎

The proof only used that `Z`-positivity is visible on single blocks.

**Definition.** An analytic ideal `I ⊇ Fin` coded in `M` is
*block-witnessed* if there is an interval partition `(I_j) ∈ M` such that
for every `A ∉ I` there is an infinite `W` with
`A ∩ ⋃_{j∈S} I_j ∉ I` for every infinite `S ⊆ W`.

**Theorem B′. [proved]** If `I` is block-witnessed and `x` splits `M`,
then for every `U₀ ∈ M` with `U₀ ∩ I = ∅`, `F_I` is not an ultrafilter
in `V`. `Fin` and `Z` are block-witnessed.

*Proof.* For `A ∈ M ∖ I`, "there is such a `W`" is `Σ¹₂` in codes from `M`
("`∉ I`" is `Π¹₁`), so a witness `W_A ∈ M` exists by Shoenfield, and its
`Π¹₁` property holds in `V`. Put `Y = ⋃_{j∈x} I_j` and argue as in
Theorem B with `S = W_A ∩ x` and `S = W_A ∖ x`. `Fin`: one-point blocks,
`W = A`. `Z`: the proof of Theorem B (there `W_A` works for every
infinite `S`). ∎

This also re-proves PR #76 Theorem 7(c).

**Proposition 3.3 (the summable ideal is not block-witnessed). [proved]**
Let `I_{1/n} = {A : Σ_{n∈A} 1/n < ∞}`. For every interval partition
`(I_j)` there is `A ∉ I_{1/n}` whose block sums `a_j = Σ_{n ∈ A∩I_j} 1/n`
tend to 0. Such an `A` has no witness `W`. Moreover, for each such `A` there
is a splitting tree `S_A` forcing `Σ_{j ∈ ẋ} a_j < ∞`, so below `S_A` the
blow-up `Y = ⋃_{j∈ẋ} I_j` does not split `A` modulo `I_{1/n}`.

*Proof.* Harmonic weights are on positive integers (ignore `0`, or give
it any finite weight). Let `s_j = Σ_{I_j} 1/n`, so `Σ s_j = ∞`. Group the
indices into consecutive finite groups `G_k` (`k ≥ 1`) with
`Σ_{G_k} s_j ≥ 1`. For `j ∈ G_k`, round **upward**: take all of `I_j` if
`s_j ≤ 1/k`; otherwise choose points of `I_j` until the sum first
reaches `1/k`. Then `min(s_j, 1/k) ≤ a_j ≤ 1/k + 1/b_j`, and
`Σ_{G_k} a_j ≥ 1/k` with no accumulated downward error (either some
`j ∈ G_k` has `a_j ≥ 1/k`, or `a_j = s_j` throughout and the sum is
`≥ 1`). So `Σ a_j = ∞`, while `a_j → 0`. *(Codex J22 item 9: the earlier
"`a_j ≈ min(s_j, 1/k)` up to an error `≤ 1/b_j`" let the rounding errors
add up across a large group, so the lower bound on the group sum needed
a direction for the rounding.)* A witness `W` would need `inf_{j∈W} a_j > 0` along some
infinite subset, which `a_j → 0` forbids (take `S ⊆ W` with
`Σ_{j∈S} a_j < ∞`). For the tree: let `E_k = {j : a_j ∈ (2^{-k-1}, 2^{-k}]}`
for `k ≥ 0` (finite sets, since `a_j → 0`); the finitely many `j` with
`a_j > 1` are free coordinates (alternatively, use all integer bands).
Put `S_A = {y : |y ∩ E_k| ≤ 1 for all k ≥ 0}`. It is a splitting tree: a
finite node can have used the allowance in only finitely many bands,
whose union is finite, and every coordinate outside that finite union can
be chosen or omitted above the node (indices with `a_j = 0` are free).
Its branches have `Σ_{j∈y} a_j ≤ Σ_k 2^{-k} + (finite weight of the free
indices with a_j > 1) < ∞`. ∎

**Proposition 3.4 (SP adds the summable hitting set). [proved]** If
`|I_j| ≥ 3` and `Σ_j 1/b_j < ∞`, then `T` (Prop 2.4) forces
`z = ω ∖ ẋ ∈ I_{1/n}`, and `z ∩ X` is infinite for every infinite
`X ∈ M`. So `SP` below `T` meets the necessary condition of PR #76
Theorem 7(b) for `I = I_{1/n}` (with `A = ω`).

*Proof.* `z` has at most one point in each `I_j`, so `Σ_{n∈z} 1/n ≤
Σ_j 1/b_j`. `ẋ` splits `X` (Lemma 1.1), so `X ∖ ẋ = X ∩ z` is infinite,
and `X ∖ z = X ∩ ẋ` is infinite too. ∎ (Codex J22 item 9: this works over
the ground and is independent of Prop 3.3. It supplies only the
necessary small hitting set; an ultrafilter surviving modulo the
summable ideal still needs a separate survival argument.)

**Verdict on Pass 3.**

- Survival modulo `Z` (the brief's question 3): **impossible**, after any
  real splitting `L[a]` (Theorem B). In particular not after `SP`.
- Survival modulo any block-witnessed ideal: impossible (Theorem B′).
- Survival modulo the summable ideal after `SP` below `T`: **open**. The
  necessary hitting set is there (Prop 3.4), and the block blow-up
  attack fails below suitable conditions (Prop 3.3). For a
  counterexample one would need, below `T`, every new real `Y` to have
  some `A ∈ U₀` with `Σ_{A∩Y} 1/n < ∞` or `Σ_{A∖Y} 1/n < ∞`.

## 4. Relation to Conjecture 11 and Schilhan's Question 7.1

Conjecture 11 is untouched: we neither found a `Δ¹₂` ultrafilter after
`SP` nor killed all of them. The splitting test (PR #76 Prop 5) is still
equivalent to the splitting part of local Conjecture 11.

For Schilhan's Question 7.1 (a `Π¹₁` ultrafilter base with `𝔲 > ℵ₁`), the
route through splitting reals with a twisted ground ultrafilter now
needs a twist ideal that is not block-witnessed. Density zero is out
(Theorem B). The summable ideal is the simplest remaining candidate.
Routes with `𝔯 = ℵ₁ < 𝔲` do not pass through splitters of `L` and are
unaffected.

*[Correction 2026-12-01: Question 7.1 is answered in print, Schilhan,
J. Symb. Logic 87 (2022) Thm 1.3, and the one-real case is on his 2020
seminar slides p. 20; see [NAMEABLE-ULTRAFILTERS-SYNTHESIS.md](NAMEABLE-ULTRAFILTERS-SYNTHESIS.md) (PR #138).]*

## 5. Status

| item | status |
|---|---|
| (F1)–(F4): `SP` proper, `ω^ω`-bounding, continuous reading, minimal, no weak Sacks property | source (Schilhan §1, citing Shelah and Spinas) |
| Lemma 1.1: generic splits `M` | proved |
| Prop 1.2: no Cohen, random, dominating reals over `L[a]`; `ω₁` kept | proved from F1, F3 |
| Remark 1.3: no Laver property | inference |
| Prop 2.1: `Γ` (bit flips, permutations) acts on `SP` | proved |
| Lemma 2.2 / Cor 2.3: orbit test; deciding conditions are tail-flip rigid | proved, for `p` forcing the ultrafilter assertion as well as membership (Codex J22 item 4) |
| Prop 2.4: rigid condition `T`; no flip for the generic real below `T` | proved; later-block coverage, both-cone premise for general names (Codex J22 item 5) |
| Prop 2.5: local flip for the block name below `P₂` | proved (at the top only); illustrative restriction deleted (Codex J22 item 6) |
| Rigid conditions dense? Hereditary flip for some name? | **open** |
| Thm B: no survival modulo `Z` after any splitter | proved |
| Thm B′: same for block-witnessed ideals | proved |
| Prop 3.3: summable ideal not block-witnessed; blow-up fails below `S_A` | proved, with upward rounding and later-band coverage (Codex J22 item 9) |
| Prop 3.4: `SP` below `T` adds a summable hitting set | proved |
| Survival modulo the summable ideal after `SP` | **open**, the new target |
| `Δ¹₂(a)` ultrafilter after `SP` over `L[a]` | **open** |

## Sources

- D. Schilhan, *Some combinatorial properties of splitting trees*,
  arXiv 2106.07511: Defs 1.1–1.2, Thm 1.3 (Spinas' characterisation),
  §1 statements of properness and `ω^ω`-bounding (Shelah), continuous
  reading of names, minimality, and the weak Sacks result. Read through
  a fetch on 2026-11-30 (first part verbatim, rest summarised); the
  bibliography entries for Shelah and Spinas were not seen.
- G. Laguzzi, H. Mildenberger, B. Stuber-Rousselle, *On splitting trees*,
  arXiv 2004.10840: credits Spinas with introducing `SP`; amoeba for
  `SP` adds a dominating real. Abstract and introduction read.
- D. Schilhan, *Coanalytic ultrafilter bases*, arXiv 1912.09138
  (Question 7.1), as in PR #76.
  Question 7.1 is answered in Schilhan, JSL 87 (2022) Thm 1.3 (see the
  correction in §4).
