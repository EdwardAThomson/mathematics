# Independent review of PR #74 (ℵ₂ and ℵ₃ routes after J5)

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](../README.md).

- PR: #74, "Repair the aleph-two and aleph-three routes after J5" (merged, head `ce49967`)
- Note reviewed: `large-numbers/CH-PRICE-BOTH-SIDES.md`, §§5j–5k, Proposition 26 and §6, diffed against `43ed909`
- Date: 2026-11-30
- Method: I read the diff and checked each step myself before reading the J5 report. Afterwards I compared with J5 and checked the cited lemma numbers against the source texts: [Fischer–Friedman](https://www.logic.univie.ac.at/~dsyfriedman/papers/joint.vera.pdf) (FF), Lemmas 9–14, and the [Fischer–Friedman–Zdomskyy 2012 preprint](https://www.dmg.tuwien.ac.at/zdomskyy/coding_ma_final_2012.pdf) (FFZ), §2. Both were read as text extractions, which lose some `∈`/`∉` symbols.
- Verdicts: HOLDS / FIX / FAILS / NOT CHECKED.

## Bottom line

Nothing FAILS. Both upper bounds (24(1), 25(1)) and both consistency proofs (24(2), 25(2)) hold at the level of a paper proof, given the cited FF and FFZ lemmas. The repairs cover every J5 finding in 12c and 13b. What is left is presentation and bookkeeping: two wording slips in the shared code, one step of the negative-bit argument that should be written out, a dropped source caveat about the FFZ preprint, and a stale status checklist.

One caution on independence. The new text follows J5's proposed fixes almost item for item. My checks agree with them, but J5 and the PR should not be counted as two separate confirmations of the same argument.

## Summary table

| # | Claim | Verdict |
|---|---|---|
| 1 | Shared code `U`: guard is first order over reals, and valid codes collapse to a real `L_λ` | HOLDS, with wording FIX |
| 2 | For `c ≥ ℵ_k`, valid codes see the true `κ_j`, and the `J` challenge forces `κ_j = ω_j` | HOLDS |
| 3 | Normal form `∀U ∀J ∀x ∃s ∀D` plus Lemma 23 gives `Π²₁` | HOLDS |
| 4 | FF Lemma 14 stationary family, with bounded pairwise intersections | HOLDS |
| 5 | Theorem 24(1): `σ_L ⊢ c ≤ ℵ₂` | HOLDS |
| 6 | Club shooting through `ω₁ ∖ S_{δ,n}` is `S₀`-proper | HOLDS |
| 7 | FF Lemmas 10–13 give `ω₁`, `S₀`, the `ℵ₂`-cc and CH below `ω₂` | HOLDS (citation checked) |
| 8 | Name bookkeeping, every real is scheduled, `c = ℵ₂` | HOLDS, prose FIX |
| 9 | Negative bits stay stationary (cone argument) | HOLDS, FIX: spell out the factorization |
| 10 | Positive certificates and the almost disjoint coding real | HOLDS |
| 11 | `σ³` matches FFZ's data (W tags, `Z`, `B`, tree bijection, `Δ`) | HOLDS; polarity of the `B` decoding NOT CHECKED |
| 12 | Theorem 25(1): `σ³ ⊢ c ≤ ℵ₃` | HOLDS |
| 13 | `P₀` preserves cardinals and the unkilled `S_ξ` (FFZ Props 2.2, 2.3, 2.6) | HOLDS as citation; FIX: restore the preprint caveat |
| 14 | The ccc quotient preserves stationary subsets of `ω₂` | HOLDS |
| 15 | Every `x` has a later partner and a comparison block | HOLDS |
| 16 | `MA_{ℵ₁}` recodes the global witnesses into one real | HOLDS |
| 17 | Proposition 26 edit | HOLDS |
| 18 | §6 status and the "Consequences" bullets | HOLDS; FIX: `CH-PRICE-CHECKLIST.md` is stale |
| 19 | Literature priority for the exact `Π²₁` consequences | NOT CHECKED (the note says this too) |

## Details

**1. Shared code: HOLDS, wording FIX.** The guard tests are well-foundedness (no real codes a descending ω-sequence of labels), the `L`-hierarchy rules checked both ways through satisfaction tables, and Tarski recursion. They use only number and real quantifiers over `U`. Mostowski collapse and induction on levels then give a real `L_λ`. Two wording fixes:
- The `|λ| = c` step needs the label domain to be all of `ℝ`, and extensionality makes the collapse injective. The text says "on all real labels" but also uses reals for tags and tuple codes. State explicitly that every real is a label, with tags and tuples coded separately, as J5 had it.
- "Below `c ≥ ℵ_k` the upper bound `c ≤ ℵ_k` already holds" should read "If `c < ℵ_k`, …".

**2. Cardinal correctness: HOLDS.** If `c ≥ ℵ_k` then `λ ≥ c ≥ κ_k`. Guard clause 3 rules out `λ = κ_k`, because `L_{κ_k}` has only `k−1` uncountable cardinals. By condensation, any constructible collapse of an `α < κ_k` lies in `L_{κ_k}`, and the true `κ_j` have no collapse in `L`. So `L_λ`'s first `k` uncountable cardinals are the true `κ_j`. With no ambient injection `κ_j → κ_{j−1}` and `κ_j ≤ ω_j`, induction gives `κ_j = ω_j`. `L_{c+ω}` is a valid code, so the guard is not vacuous. If alignment fails while `c ≥ ℵ_k`, the sentence is simply false, which is harmless for both directions.

**3. Normal form: HOLDS.** The guard and alignment do not depend on `x, s, D`, so they can move inside. Lemma 23 then removes `∀D` after `∃s`: a counterexample family is chosen by AC and coded as one set of reals. The ambient club challenge `D` ranges over sets of labels, so it reaches every actual club, including clubs outside `L`.

**4. Stationary family: HOLDS.** FF Lemma 14 gives `⟨S^β : β < ω₂⟩`, where `S_β` is the set of `i` at which the canonical ◊-sequence guesses the `L`-least code `A_β` (`D_i = A_β ∩ i`). FF only says the sets are "almost disjoint". The note's first-difference argument supplies the bounded intersection that is actually used: if `A_β, A_{β'}` first differ at `η`, no `i > η` is in both. The indexing `S_{δ,n} = S_{ω·(δ+1)+n}` is injective and never hits the reserved `S₀`. Reading the family over `L_{κ_2}` matches FF, where it is Σ₁ over `L_{ω₂}` with parameter `ω₁`.

**5. Theorem 24(1): HOLDS.** For a genuine `U`, the block `δ_x` gives `x = {n : S_{δ_x,n}` nonstationary in `V}`. Positive bits show a `V`-club, and negative bits meet every `V`-club. So `x ↦ δ_x` injects into `κ_2 = ω₂`.

**6. `S₀`-properness of the kill steps: HOLDS.** Let `M ∩ ω₁ ∈ S₀`. The bound on `S₀ ∩ S_{δ,n}` lies in `M`, so `M ∩ ω₁ ∉ S_{δ,n}`. Meeting `M`'s dense sets by end-extension and then appending `M ∩ ω₁` gives an `M`-generic condition. Bounded intersection persists to extensions.

**7. Iteration lemmas: HOLDS, citation checked.** In FF:
- Lemma 10: an `S`-proper poset preserves `ω₁` and stationary subsets of `S`.
- Lemma 11: a CS iteration of `S`-proper posets is `S`-proper.
- Lemma 12: under CH, a CS iteration of length `≤ ω₂` of `S`-proper posets of size `ω₁` is `ℵ₂`-cc.
- Lemma 13: under CH, the same with length `< ω₂` forces CH.

"Lemmas 10–13" is right. J5's "11–13" leaves out the one-step lemma that the note uses. Each iterand has size `ℵ₁` under the intermediate CH: closed countable subsets of `ω₁`, Cohen, and coding a subset of `ω₁`.

**8. Bookkeeping: HOLDS, prose FIX.** The conclusion is standard. For `β < ω₂`, `P_β` has a dense set of size at most `ℵ₂`. A nice name for a real is countably many antichains of size `≤ ℵ₁`, so there are `ℵ₂^{ℵ₁} = ℵ₂` names (GCH in `L`). Final-stage names have bounded support by the `ℵ₂`-cc. A `(β,i)` schedule with each pair appearing cofinally often catches every real. The paragraph phrases this as "labelled maximal antichains … `(ℵ₂)^{ℵ₁}` choices per coordinate", which is hard to follow. Rewrite it as the three-sentence count above.

**9. Negative bits: HOLDS, FIX.** The argument is right, but write out the step "Lemma 11 applied below `p`". Let `ε` be the start of block `δ` and `p ∈ G_ε` force `n ∉ x`. Then:
- Every iterand of `P_ε` is `S_{δ,n}`-proper, since each one kills a different index or is proper.
- In `V[G_ε]`, every iterand of the tail is `S_{δ,n}`-proper. The tail is trivial at slot `(δ,n)`, and every other slot kills a set with bounded intersection with `S_{δ,n}`.
- The two pieces compose, and Lemma 10 then gives stationarity in the final model.

As written ("the same end-extension argument gives `S_{δ,n}`-properness throughout this restricted iteration") the reader has to reconstruct this.

**10. Positive certificates: HOLDS.** Almost disjoint coding with finite stems and finite protection sets from the target set is σ-centered. The decoding `{ξ : s ∩ a_ξ` finite} is absolute, and the clubs stay clubs once `ω₁` is preserved.

**11. `σ³` against FFZ: HOLDS, one point NOT CHECKED.** The following match the preprint text:
- `W_α` is the `L`-least subset of `ω₂` coding `α`.
- `0(D)=W_{ω·α+n}`, `I(D)=W_{ω·α}`, and `II(D)` codes the pairs `(γ, η ∈ C_γ)` for `γ ∈ T`.
- `Even(Z) = D`.
- `X` codes `Z` almost disjointly over `⟨B_ξ : ξ < ω₂⟩`.
- Trees are identified with subsets of `ω₁` by the `L`-least bijection `ω^{<ω₁} ↔ ω₁`. Since `P₀` is ω-distributive (Prop 2.2), the nodes are in `L` and the order is sequence extension.
- `x∗y` and `Δ` match.
- Specialization happens for `n ∈ Δ(x∗y)`, and the branch case otherwise.

Not checked: whether FFZ's decoding of `Z` from `X` uses "`X ∩ B_η` bounded" for membership in `Z` or the complement. The extraction loses that polarity. The sentence must use FFZ's convention, so confirm it against the PDF.

**12. Theorem 25(1): HOLDS.** At a fixed `α`, the two-sided ambient test fixes each `T_n`, and the canonical bijection fixes its order. If distinct `x, x'` share `α`, then `x∗y ≠ x'∗y'`, so the two `Δ` patterns differ at some `n`. Then the same tree is both special and has a branch of type `ω₁`. That is impossible, because a specializing map would be injective on an uncountable chain into `ω`.

**13. `P₀`: HOLDS as citation, FIX.** FFZ Props 2.2 (ω-distributive), 2.3 (the unkilled `S_{ω₁·(ω·α+n)+γ}` stay stationary) and 2.6 (`ω₃`-cc) are as cited, and the preprint itself concludes that `P₀` preserves cardinals. However, J5's "outside the brief" finding was that the preprint's Claim 2.5 and the end of the proof of 2.3 have direction slips. The old note carried a source caveat. The new text drops it and tags the proof plain **[paper]**. Restore one line: the argument relies on the 2012 preprint's Prop 2.3, whose printed proof needs the J5 corrections, and the journal version was not compared.

**14. ccc quotient: HOLDS.** For a name `Ċ` for a club in `ω₂`, `f(β)` = sup of the countably many possible values of `min(Ċ ∖ β)` is `< ω₂`. The closure points of `f` form a ground-model club forced into `Ċ`.

**15. Partners: HOLDS.** FFZ's proof of Lemma 2.8 gives, for every `x < y`, a limit stage `α` with `F(α) = {σ_x, σ_y}`, where `F` is cofinal in limits. Later reals exist, from Cohen reals at later successor stages, so each `x` has a later partner.

**16. MA recoding: HOLDS.** FFZ has MA with `c = ℵ₃`, so `MA_{ℵ₁}` holds. Meeting `ℵ₁` dense sets, namely protection for `ξ ∈ E` and large intersections for `ξ ∉ E`, codes exactly `E ⊆ ω₁`. Because `c = ℵ₃`, every valid `U` is genuine, so the decoded data are the same for every labelling.

**17. Proposition 26: HOLDS.** The new threshold `c ≥ ℵ_n` agrees with the guard.

**18. Status: HOLDS, FIX.** §6 and §1 are consistent with the repaired proofs, and the old "whether ℵ₃ has a `Π²₁` route is open" line is correctly gone. But `large-numbers/CH-PRICE-CHECKLIST.md` still lists Thm 24(2) as **[sketch]** and Thm 25(2) as **[conditional]**, and line 56 says ℵ₃ is "conditional on FFZ". Update these to "paper proof, using cited FF/FFZ lemmas", with the preprint caveat from item 13.

**19. Priority: NOT CHECKED.** I did no literature search. J5's caution stands, and the note correctly leaves priority open.

## Coverage of J5

| J5 item | Addressed in #74? |
|---|---|
| 12c.1 FF Lemma 14 family, reserved `S₀`, one name per block | Yes |
| 12c.2 `S₀`-properness, cone argument | Yes (see FIX 9) |
| 12c.3 name schedule and counting | Yes (see FIX 8) |
| 12c.4–5 model-code guard, nonvacuity, alignment | Yes (see FIX 1) |
| 12c.6 tags, ambient challenges, Lemma 23 | Yes |
| 13b guard for `k = 3`, FFZ data, MA recoding | Yes |
| 12e/19 literature priority | Left open, correctly |
| Outside brief: FFZ preprint Claim 2.5 / Prop 2.3 slips | Partly. The note cites Prop 2.3 without copying displays, but drops the caveat (FIX 13) |
