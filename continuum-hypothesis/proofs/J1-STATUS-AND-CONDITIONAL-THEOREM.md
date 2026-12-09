# J1 status: the conditional theorem that PRs #90–#107 give together

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](README.md).

Written 2026-12-01. Consolidation note for the CH-compression conjecture
(J1). It contains **no new mathematics** and makes no attempt at the positive
proof. It restates, as one conditional theorem, what PRs #90, #95, #100, #103
and #107 prove between them. It lays out the dependency chain with a status
tag on every link and checks each join between notes. Frozen checklist:
`J1-STATUS-AND-CONDITIONAL-THEOREM-CHECKLIST.md` (one pass).

*Codex review J35 applied 2026-12-01* (report
`reviews/reports/J35-j1-conditional-theorem.md`: 9 HOLDS, 5 FIX, 1 FAILS),
together with the J28, J29 and J31 findings on the notes it cites.
Theorem A's assembly and Joins 1–5, 7, 8 and 10 hold. **FAILS, item 6:**
§7 misread a "yes" to Question F; a yes is a counterexample to the
conjecture, and R\* is only a necessary test (§7 rewritten). Item 2: L6–L8
are retagged **[refereed]** (J24, J26), and the Inputs column is the
dependency order. Item 3: the scope of C1–C6 is restated, and C2 no longer
rests on PR 100's Lemma 2 equality, which J28 withdrew. Join 6: `H_N` is a
separate, stronger hypothesis. Join 9 (with J28 item 4): the normal form is
used in its coding form. Item 5: §6 is synchronized with what §7o actually
says. Edits are marked "(Codex J35 …)".

Sources read for this note (all on `main` at `83093f7`):
`CH-AS-COMPRESSION.md` §§6★, 7a (Theorem 8, Corollary 9), 7c (Lemma G′,
Theorem 16), 7f, 7o (Theorem 41);
`reviews/reports/J4-PR54-main-chain-b.md`; `reviews/reports/J1-PR54-main-chain-a.md`
(summary table); `reviews/J1-INFINITE-PREFIX-NOTES.md` (#90);
`reviews/J1-GENERIC-WITNESS-NOTES.md` (#95);
`reviews/J1-RESIDUAL-UNIVERSE-NOTES.md` (#100);
`reviews/J1-PERFECT-TREE-CODING-NOTES.md` (#103);
`reviews/J1-RIGID-JENSEN-BLOCKS-NOTES.md` (#107);
`reviews/J1-J2-DEPENDENCY-STATUS.md`; `reviews/CODEX-REVIEW-QUEUE.md`.

**Tags.** **[refereed]**: checked by an independent review report in
`reviews/reports/` (named). **[paper]**: proved in a project note by its
originating thread, not yet independently checked (the Codex row is named).
**[lit]**: a published or classical result, cited. Nothing here is
Lean-checked. As of `83093f7` none of the Codex rows J24, J26, J28, J29, J31
had been run. *Update 2026-12-01:* all five have now reported (J24, J26 in
PR 125; J28, J29, J31 and J35 in PR 132) and their findings are applied.

## 1. Notation

- `σ` is a `Π¹₃` sentence with ZFC + `σ` ⊢ CH. `H` is `∀x (ℝ ⊄ L[x])`.
  The conjecture is ZFC + `σ` ⊢ `¬H`.
- `S_λ` is the countable-support Sacks iteration of countable length `λ`,
  `s̄` its generic (`CH-AS-COMPRESSION.md` §7o).
- For a real `r` and `λ < ω₁`, a λ-sequence of reals `y = ⟨y_γ : γ < λ⟩` is
  **strongly new over** an inner model `N` if `y_γ ∉ N[y↾γ]` for every
  `γ < λ`.
- A **generic witness** for `(r, λ)` in `W` is a pair `(N, y)`: `N ⊨ ZFC` an
  inner model of `W` with `r ∈ N`, and `y` a λ-sequence of reals, strongly
  new over `N`, lying in a set-generic extension `N[G] ⊆ W` of `N`.
  This is the #95 definition with the target set `[q]` dropped. That is
  harmless, because Theorem 41 step 3 moves any such `y` into any `[q]`
  coded in `r` by the fibre homeomorphisms `h` (#100 Prop 3, #103 Thm 2.3;
  J4 item 4c). See Join 7.
- `W` is **λ-forcing-flat at `r`** if it has no generic witness for
  `(r, λ)`. `W` is **forcing-flat** if it is λ-forcing-flat at `r` for some
  real `r` and some countable `λ`.

Two monotonicity facts, both immediate from the definition:

- a witness for `(r, λ′)` restricts to one for `(r, λ)` when `λ ≤ λ′`. So
  λ-flatness at `r` implies λ′-flatness at `r` for every `λ′ ≥ λ`;
- a witness for `(r′, λ)` is one for `(r, λ)` when `r ∈ L[r′]`. So
  flatness at `r` implies flatness at every `r′` that computes `r`.

For `λ = ω` there is an equivalent form (#107 Theorem 2.2): `W` has a
generic witness for `(r, ω)` iff some `N ∋ r` has a set-generic
`N[G] ⊆ W` containing an ω-sequence of reals with **infinitely many** terms
`y_n ∉ N[y↾n]`. (The terms that are not new are dropped; the rest form a
strongly new ω-sequence.)

## 2. The conditional theorem

> **Theorem A** [paper, conditional on the chain in §3]. Let `σ` be `Π¹₃`
> with ZFC + `σ` ⊢ CH. Then every model `W` of ZFC + `σ` + `H` is
> forcing-flat: there are a real `r` and a countable `λ` such that no inner
> model `N ∋ r` of `W` has a set-generic extension `N[G] ⊆ W` containing a
> λ-sequence of reals strongly new over `N`.
>
> Equivalently: ZFC + `σ` ⊢ `¬H ∨ "V is forcing-flat"`.

*Proof (assembly only).* Let `W ⊨ σ + H` and suppose `W` has a generic
witness for every `(r, λ)`. Fix `λ` and the data `θ, f, q` of Theorem 41,
with `r` coding `λ`, `q` with its fibre maps, `f` and the real parameters
(J4 item 4d). Move the witness into `[q]` by step 3's homeomorphisms
(Join 7). #95 Lemma 1, through Theorem G_λ, gives the conclusion of
Theorem 41 at `λ`: `W ⊨ θ(f(z))`, hence `W ≺_{Σ¹₃} W[s̄↾λ]`. This holds for
every countable `λ`. So Lemma G′ holds for `W` (J4 item 4e). Theorem 16,
with Schilhan's Cor 3.5, then puts `σ` into `W[s̄↾ω₂] ⊨ ¬CH`, which
contradicts ZFC + `σ` ⊢ CH. ∎

The "equivalently" uses #100 Lemma 4 in its coding form (Codex J35 Join 9,
J28 item 4): any witness over `N` can be taken over a base `L[r, p]`, with
`p ∈ N` a set of ordinals coding the transitive closure of the actual set
forcing and its name. No bound on the size of a generated Boolean algebra
is used. So "V is forcing-flat" is first-order: it quantifies over reals,
countable ordinals, sets of ordinals `p`, forcings in `L[r, p]` and filters
in `V`. See Join 9.

**Corollary A′ (the `λ = ω` reading)** [paper]. If, in Theorem A, the
failing `λ` can be taken to be `ω` (or any shorter length, which by
monotonicity implies ω-flatness; Codex J35 item 1), then `W` contains no ω-sequence of reals
with infinitely many terms new over `N` and the earlier terms, inside any
set-generic `N[G] ⊆ W` with `r ∈ N` (#107 Theorem 2.2).

**Scope warning.** Theorem A gives flatness at *some* `λ`, which may be
larger than `ω`. ω-flatness is the *strongest* infinite flatness (by
monotonicity it implies λ-flatness for every `λ ≥ ω`). So Theorem A does
**not** say that a model of `σ + H` is ω-flat, and an ω-witness alone does
not rule a universe out. This is Join 4 below. The short description "the
model has no ω-sequence with infinitely many new terms inside a set-generic
extension of an inner model" is accurate only as Corollary A′.

## 3. The dependency chain

The dependency order is given by the **Inputs** column, not by the order
of the rows (L1 cites L2 below it, and L9 serves only the first-order
statement; Codex J35 item 2).

| Link | Statement | Where | Status | Inputs |
|---|---|---|---|---|
| L1 | **Theorem 16**: Lemma G′ for `W ⊨ σ + H` ⇒ the conjecture (by contradiction, in `W[s̄↾ω₂]`) | `CH-AS-COMPRESSION.md` §7c | **[refereed]** J4 item 6, HOLDS (as an implication) | L2; Baumgartner–Laver (`S_{ω₂}` over a CH model is proper, `ℵ₂`-cc, adds `ℵ₂` reals) **[lit]** |
| L2 | **Schilhan Cor 3.5**: `W[s̄↾ω₁] ≡_{Σ¹₃} W[s̄↾ω₂]` over any ground | Schilhan arXiv 2506.15308; note §§7c, 7f | **[lit]**; its use **[refereed]** J4 items 5a, 5c HOLD; **J4 item 5b FIX written in as a sketch** (homogeneity of `S^{*ω₁}`, asserted in the source without proof; J4 cone-isomorphism sketch now in note §7f, medium confidence, limit step not written out) | — |
| L3 | **Corollary of Theorem 41**: Theorem 41's conclusion for every countable `λ`, in `W` only ⇒ Lemma G′ for `W` | §7o; J4 item 4e and "Outside the brief" 2 | **[refereed]** J4 item 4e HOLDS | stage `ω₁` adds no reals **[lit]**; Shoenfield **[lit]** |
| L4 | **Theorem 41 under the (P_λ) reading**: if the step-3 strongly new `z ∈ [q]` gives a condition `q′ ≤ q` forcing `s̄ ∈ Y`, then `W ≺_{Σ¹₃} W[s̄↾λ]` | §7o; J4 "A weaker antecedent suffices" | **[refereed]** J4 items 4a, 4c, 4d HOLD; item 4b FIX (step-1 wording) is **bypassed** by (P_λ); §7o step 1 was reworded to absolute containment and the bypass noted there (PR #122) | L5–L7 |
| L5 | **Theorem 41 step 3**: from `H`, build a strongly new `z ∈ [q]` in `W` by `z_β = h_{z↾β}(y_β)`; and conversely, any strongly new `y` over `N ∋ r` gives a strongly new `z ∈ [q]` over `N` with `N[z↾β] = N[y↾β]` | §7o; #100 Prop 3, #103 Thm 2.3 | **[refereed]** J4 item 4c HOLDS (construction over `L[r]`). The "over `N`" form: **[refereed]** by J35 Join 7 (HOLDS: the fibre maps and their inverses are internal to the prefix extensions), and its uses in #100 Prop 3 (J28 item 3: the transfer holds; the Prop is corrected for an unrelated equality) and #103 Thm 2.3 (J29 item 4 HOLDS) | `H` (only for building from scratch) |
| L6 | **#95 Lemma 1**: a generic witness `(N, z)` for `(r, λ, q)` gives `W ⊨ θ(f(z))`, i.e. Theorem 41's conclusion at `λ` for this `q` | `reviews/J1-GENERIC-WITNESS-NOTES.md` §4 | **[refereed]** Codex **J26** item 3 HOLDS; J26 FIXes applied (PR 127) | L7; Shoenfield **[lit]** |
| L7 | **Theorem G_λ**: if `N ∋ r`, `P ∈ N`, `p ⊩ ż ∈ Y ∩ [q]` and `ż_β ∉ V[ż↾β]` for all `β < λ`, then there is a continuous `F ∈ N` whose image `q′ ⊆ [q]` is an `S_λ`-condition with `F(b) ∈ Y` in every outer model. So `q′` forces `s̄ ∈ Y` over any `W ⊇ N` | #95 §3 | **[refereed]** Codex **J26** (item 2: capture, ordinal-cutoff algebras, first opened disagreement, outer-code reading; FIXes applied, PR 127) | L8; `S_λ`-conditions in continuous-fibre form (J4 item 4a, Schilhan Def 2.5, Fact 2.6) **[refereed/lit]** |
| L8 | **#90 Theorem G fusion**: the splitting Claim and the coherent projection invariant (I) for complete subalgebras `B_n` generated by `ż↾n` | `reviews/J1-INFINITE-PREFIX-NOTES.md` §2 | **[refereed]** Codex **J24** (forcing-data capture, internal `c*`, relative set-up; FIXes applied, PR 127) | complete subalgebras, projections, intermediate models `𝕄[G ∩ B_n] = 𝕄[ż↾n]`, forcing theorem for countable transitive models of ZFC⁻ **[lit]** |
| L9 | **#100 Lemma 4** (normal form, coding form): a witness over `N` gives one over `L[r, p]`, `p ∈ N` a set of ordinals coding the forcing and its name | #100 Pass 2 | **[refereed]** in the coding form: Codex J28 item 4 (FIX, applied: the `|B| ≤ 2^{ℵ₀}` bound is withdrawn) and J35 Join 9 | used only to make "forcing-flat" first-order (Join 9) |

All of L1 and L3–L9 are now refereed or cited (Codex J35 item 2). L7 and L8
(one fusion argument, written twice) and L6 were checked by J24 and J26,
with their FIXes applied. The one open qualification on the chain is
**L2**: J4 FIX 5b is written in only as a medium-confidence sketch, with
the limit step not written out.

**Off the chain** (needed by none of L1–L9):

- Lemmas 47–49 and Theorem 50 (`M_λ`). #95's inventory showed Theorem 41
  consumes only (P_λ), for the single step-3 witness. The J1 report's FAILS
  (Lemma 49) and FIXes (1a–1d, 2, 3) no longer touch the route.
- Prop 42 (`M_n`). G_λ covers finite `λ` too.
- #90's E, R1, R2, R6, `I_ω`, P1, P2 (PR #72 and #84 material). G_λ reads
  the forcing condition straight off the fusion.
- #90 Corollary V and the sharp-type case (#90 §4). Corollary 9 excludes
  sharps in models of `σ`, so this case cannot arise (#95 §6).
- Corollary 9 (J11, not sent), #100 Lemma 2, Prop 6, Theorem 7 and
  Lemma 1, and everything in #103 and #107 beyond Theorem 2.3 and
  Theorem 2.2. These
  describe the shape of a flat universe or exclude particular families
  (§4). Theorem A does not use them.

## 4. What Theorem A excludes

Each line says which universes have generic witnesses, so (by Theorem A)
satisfy no `Π¹₃` sentence implying CH unless `¬H`. The `λ` column matters
(Codex J35 item 3): a universe is excluded outright only if it has
witnesses for **every** `(r, λ)`, or if an instance directly contradicts
known flatness at its own parameter `r` and length `λ`. A result at one
parameter or length must be applied at that instance.

| # | Universe has witnesses when | `λ` | Where | Status |
|---|---|---|---|---|
| C1 | `W ⊨ H` and `W ⊆ L[x][G]`, a set-generic extension of `L[x]` with `x ∈ W` ("set-forcing universes", for example `ℵ₁` Cohen or random reals over `L`, the Sacks model `W_S`, Jensen iterations of length `ω₁`, the ω₁ Laver model) | every `(r, λ)` | #95 Prop 2 | **[refereed]** J26; J35 Join 10 HOLDS; intermediate-model theorem **[lit]** |
| C2 | (H_OD): no real `s` has `ℝ ⊆ HOD_s^{L(ℝ)}`. Hence models of `σ + H` have `ℝ ⊆ HOD_s^{L(ℝ)}` for some `s` (#95 Thm 4) | every `(r, λ)` | #95 Prop 3 (uses only the one-sided Vopěnka inclusion `N[t] ⊆ HOD_{r,t}`) | **[refereed]** J26, J35 item 3; Vopěnka **[lit]**. Not supported by #100 Lemma 2's equality, which J28 withdrew (FAILS) |
| C3 | `W` has a good base `N ∋ r` (all reals set-generic over `N` inside `W`, and no real `t` with `ℝ ⊆ N[t]`) | every `λ`, at reals `r ∈ N`. Full exclusion needs coverage of all `r`, or a good base at the actual flatness parameter | #100 Thm 5 | **[refereed]** J28 item 5 HOLDS |
| C4 | (IT) presentation `W = L[⟨a_α⟩]`, with the (IT) hypotheses, and some block `W_{β+λ}` set-generic over `W_β ∋ r`; in particular every `W_γ` set-generic over one `L[x]` ("locally generic") | that `λ` at that `r`; every `λ` in the locally generic case | #103 Thm 2.3, Cor 2.6, Cor 2.7 | **[refereed]** J29 items 4, 5 HOLD |
| C5 | Some ω-sequence in a set-generic extension `N[G] ⊆ W` of an inner model `N ∋ r` has infinitely many new terms; in particular blocks encoded over a larger base `L[x, R]` with that extension inside `W` (#107 Thm 2.1, Cor 2.3) | **`ω` only**, at that `r` | #107 Thm 2.2, Cor 2.3 (Prop 3.1 is not part of the warrant) | **[refereed]** J31 items 5, 6 (FIXes applied); J35 Join 8 |
| C6 | Twisted breaks: a block `b` strongly new over some `N[h] ∋ R`, inside a set-generic extension `N[h][b] ⊆ W`, and recoded by maps from `N[h]` that are invertible on their ranges | that `λ` at that `r` | #103 Prop 3.2 | **[refereed]** J29 item 6 (FIX applied: the fixed-bit overwrite was not invertible) |

**Consequence of C1** [paper, conditional on Theorem A]. ZFC + `σ` + `H`
proves that `V` is not inside a set-generic extension of any `L[x]` with
`x ∈ V`. Every model in which `H` holds and that is built by set forcing over
some `L[x]` is excluded. This is #95 Theorem 4's second clause.

**Shape of a flat model** (from #100 Theorem 7, which also uses Corollary 9
and #100 Prop 6; with the qualifications of Codex J28 items 3, 6 and 7): at
the fixed pair `(r, λ)`, one may take `W = L[A]`, `A ⊆ ω₁`, `V = HOD_s`; no
real has a sharp; no real is Cohen or random over any inner model (given
Corollary 9); OD-chain_λ(r) fails, which is only a necessary condition,
since OD-chain is sufficient but not shown equivalent to a witness over
`HOD_r`; every set-forcing ground of `W` containing `r` is within one real
of `ℝ^W`. The almost-disjoint coding consequence holds only for finite-stem
coding with the canonical initial-segment family, and Remark 8's
"single use" conclusion is only a conditional obstruction.

## 5. The joins

Each join is a place where one note's output is another note's input.

| Join | From → to | What must match | Finding |
|---|---|---|---|
| 1 | #90 Thm G → #95 G_λ | Hypothesis form (`ż_β ∉ V[ż↾β]`), base model, output | **Matches.** G_λ re-runs #90's fusion with a base `N` and ordinal-indexed coordinates. It needs no E, R6, `I_ω`, P1 or `H`. New in G_λ: `B_β` at limit `β` is generated by `⋃_{γ<β} B_γ`, and coordinates are inserted below existing ones. #90 has neither (it is `λ = ω`), so these steps are checked only in J26, not J24. |
| 2 | G_λ → #95 Lemma 1 | `N[z↾β]` computed in `W` is the intermediate model of `N[G]`; `z ∈ Y` transfers to `N[G]`; `q′ ∈ N ⊆ W` is an `S_λ`-condition of `W` | **Matches.** Shoenfield gives `z ∈ Y` in `N[G]`. `q′` is a closed set with perfect fibre trees coded in `N`, which is an `S_λ`-condition in `W` by J4 item 4a. Its "forces `s̄ ∈ Y`" holds over every outer model, because each `F(b)` carries its `Σ¹₂` witness in a transitive `𝕄[G_b]`. |
| 3 | Lemma 1 → Theorem 41 (P_λ) | The witness is for the `r` of Theorem 41 (coding `λ`, `q`, fibre maps, `f`, parameters) | **Matches.** Theorem A's "some `r`" ranges over these reals. By monotonicity, flatness at one `r` gives flatness at every `r′` computing it, so the choice of coding is immaterial. |
| 4 | Theorem 41 → Lemma G′ (J4 4e) | Which `λ` are needed | **Scope finding** (Codex J35 Join 4 HOLDS). Lemma G′ needs Theorem 41 at **every** countable `λ` (or a cofinal set of stages), not only `λ = ω`. So Theorem A yields flatness at some `λ`, and the `λ = ω` reading (Corollary A′, the phrase "no ω-sequence with infinitely many new terms") holds only when the failing `λ` is `ω` or shorter. No note claims more than this, but the short summaries of #107 do read as if `λ = ω` were the whole story. |
| 5 | Lemma G′ → Theorem 16 | Lemma G′ needed only for `W ⊨ σ + H`; `W ⊨ CH` | **Matches.** J4 "Outside the brief" 2: G′ is needed only in `W`, which is what L3–L7 deliver. `W ⊨ CH` comes from `σ`. |
| 6 | Use of `H` across notes | Where `H` enters | **Consistent, restated after Codex J35 Join 6.** `H` supplies the choices in Theorem 41's original step 3 (building `z` from scratch) and in #95 Prop 2 (choosing `y_β ∉ L[x, r, z↾β]`). #95 Prop 3 uses the stronger (H_OD). #100 Thm 5 uses its own `H_N`, a **separate, stronger** good-base hypothesis (it implies `H` when `N ⊇ L`); `H_N` is not a consequence of `H`. The transfer from an already supplied witness (G_λ, Lemma 1) and the block constructions (#103 Thm 2.3, #107 Thm 2.2) use no `H`. #90 Lemma A agrees. In Theorem A, `H` is part of the input of the Theorem 16 reduction (`W ⊨ σ + H`). Note that generic witnesses at every `(r, λ)` would themselves imply `H` (take `λ = 1`). |
| 7 | Definition of a generic witness across #95, #100, #103, #107 | Same objects; dependence on `q` | **Matches.** All four use `N ⊨ ZFC` inner, `r ∈ N`, `N[G] ⊆ W`, strongly new over `N`. #95 puts `z ∈ [q]`; #100 Prop 3, #103 Thm 2.3 and #107 Thm 2.2 all produce `z` from an arbitrary strongly new `y` by step 3's homeomorphisms, which keeps `N[z↾γ] = N[y↾γ]` because `r ∈ N`. So witness existence does not depend on `q`, as #100 Prop 3 states. |
| 8 | #107 Thm 2.2 → the exclusions | `λ = ω` vs general `λ` | **Scope finding.** Thm 2.2 and Cor 2.3 give witnesses at `λ = ω` only. The extension to `λ > ω` is **[expected]** in #107 (uniform absorption at limits). Even with it, an ω-witness never gives a λ-witness for `λ > ω` by itself (Join 4). So #107's verdict "the rigid family is dead for every construction by set forcing over an inner model" is established at `λ = ω`. For a construction to be excluded outright, it needs witnesses at every countable `λ`, for example via C1 or C4. |
| 9 | Theorem 16's meta-argument ↔ Theorem A's hypothesis | Is "not forcing-flat" a sentence the argument can carry? | **Matches, with the coding form of #100 Lemma 4** (Codex J35 Join 9, FIX applied; J28 item 4). Theorem 16 runs inside an arbitrary model `W`, so a semantic reading suffices. For the theory-level form (ZFC + `σ` ⊢ `¬H ∨ flat`): choose in `N` a set of ordinals `p` coding the transitive closure of the actual set poset `P` and its name for the sequence. Then `P` and the name belong to `L[r, p] ⊆ N`, the same filter is generic over `L[r, p]`, its valuation gives the same sequence, and `L[r, p][y↾γ] ⊆ N[y↾γ]` preserves strong newness downwards. No bound on a generated Boolean algebra is used. |
| 10 | #95 Prop 2 and Thm 4 → "set-forcing universes" | Is `x ∈ W` required? | **Matches.** Prop 2 assumes `x ∈ W` (it uses `L[x, r] ⊆ W` as the base). Every universe of the form `L[x][G]` contains `x`. |

No join is broken. Joins 4 and 8 restrict the scope of the informal
summaries, not of any stated theorem. Codex J35: Joins 1–5, 7, 8 and 10
HOLD; Joins 6 and 9 are FIXes, applied above.

## 6. Open FIX items that touch the chain

| Item | Source | Touches | Status |
|---|---|---|---|
| **J4 5b**: homogeneity of `S^{*ω₁}` in Schilhan's proof of Thm 3.4 (used by Cor 3.5) | J4 report | L2, hence L1 | **Outstanding at proof-detail level** (Codex J35 item 5). The J4 cone-isomorphism sketch is in §7f of the note (2026-12-01), with its caveat: medium confidence; closedness at limit coordinates not written out; no citation checked. A wording change has been applied; the proof detail has not. |
| J4 4b: Theorem 41 step 1 says "the inclusion is absolute" | J4 report | L4 | **Applied and bypassed.** §7o step 1 is reworded to absolute containment (PR #122), and the (P_λ) bypass is explained there: G_λ outputs a condition forcing `s̄ ∈ Y` directly. |
| J4 "Outside the brief" 1: update §6★, §7o, §7f and the dependency status | J4 report | documentation | **Partly open.** §7o and §7f are updated (PR #122). §6★ still has the old certification description (item 4 says the J4 implications are uncertified). |
| J4 "Outside the brief" 2: Theorem 41 corollary needs `M_λ` (or (P_λ)) only in `W` | J4 report | L3 | Used in that form here (Join 5). In §7o the single-`W` clarification is a paragraph placed **before** the displayed corollary, which itself keeps the older wording "in every universe of `H`". |
| J28 item 4 / J35 Join 9: normal form | J28, J35 reports | L9 | **Applied** (2026-12-01): #100 Lemma 4 is stated in the coding form, and the size bound is withdrawn. |
| J1 items 1 (FAILS), 1a–1d, 2, 3 | J1 report | Lemmas 47–49, Theorem 50 | **Off the chain** since #95. They matter only if someone wants `M_λ` itself. |
| J1 item 11 / X1: the ω₁ Laver model `W₁` | J1 report | — | **Off the chain.** `W₁` is a set forcing over `L` with `H`, so C1 gives witnesses there at every `λ` (#95 Prop 2 says so). Conditionally on Theorem A, `W₁` satisfies no `Π¹₃` sentence implying CH. |

## 7. The single residual question

> **Question F (flatness).** Is there a `Π¹₃` sentence `σ` with
> ZFC + `σ` ⊢ CH such that ZFC + `σ` + `H` + "V is forcing-flat" is
> consistent? That is: can a model of `σ` in which no real constructs all
> reals have, for some real `r` and countable `λ`, no λ-sequence strongly
> new over an inner model `N ∋ r` inside any set-generic extension of `N`?

If the answer is no, the conjecture follows (conditionally on §3). If yes,
the conjecture is **false**: a model of ZFC + `σ` + `H` shows, by
soundness, that ZFC + `σ` does not prove `¬H`, for that very `σ`. The extra
flatness property does not change this. *Corrected after Codex J35 item 6
(FAILS):* the earlier text said that a "yes" gives nothing and is only
where the proof route stops; that was wrong. (This is a corrected reading
of a hypothetical "yes", not evidence that Question F has a yes answer,
and it does not affect the assembly of Theorem A.)

**Relation to Question R\* (#107).** R\* asks whether a rigid uniform
ω₁-iteration of perfect-tree codings can absorb every ω-block (all but
finitely many terms already in `N[y↾n]` over every `N` that sees the block as
generic). R\* looks only at selected rigid (IT) blocks of length `ω`, so it
is a **necessary obstruction for ω-flatness in that family**, not a
characterization of Question F, even restricted to that family and to
`λ = ω`: other inner extensions or sequences could supply a witness (Codex
J35 item 6). To exclude a model by this route it is sufficient to have
witnesses at every `(r, λ)`. #100 Theorem 7 item 6 is the general necessary
condition at a fixed `(r, λ)`.

Known constraints on a "yes" (§4), each at the parameter and length where
it applies (Joins 4 and 8): it is not inside a set-generic extension of
any `L[x]` (C1); it is not locally generic (C4); it has no good base at its
flatness parameter (C3); all its reals are `OD_s` in `L(ℝ)` (C2); it has no
sharps and no Cohen or random reals over any inner model. Twisting (C6) or
encoding over a larger base (C5) cannot make its blocks, but only at the
lengths those results reach: C5 rules out ω-flatness at the corresponding
parameter, and an ω-witness alone does not contradict flatness at a longer
`λ`. #107 reports that, in the references it checked, the only
non-set-generic Jensen-type reals come from Friedman's class forcings, and
those are single reals (the non-set-genericity of the 1990 real is
unverified; Codex J31 item 1).

## 8. Codex row J35 and reading order

Row **J35** (appended to `reviews/CODEX-REVIEW-QUEUE.md`) checks this note:
the statement of Theorem A, the tags in §3, the joins in §5 and the scope of
§4. It does not re-check the internal proofs. Those are the existing rows,
which this note lets Codex read in dependency order:

1. **J24** (#90): the fusion, invariant (I) and splitting Claim (L8).
   Load-bearing.
2. **J26** (#95): G_λ, especially limit coordinates and insertion below
   existing coordinates (Join 1), Lemma 1, Props 2 and 3 (L6, L7, C1, C2).
   Load-bearing.
3. **J28** (#100): Lemma 4 (L9), Theorem 5, Prop 3, Lemma 2 (C2, C3).
   Corollaries and the first-order form.
4. **J29** (#103): Theorem 2.3, Cor 2.6, Cor 2.7, Prop 3.2 (C4, C6).
   Corollaries only.
5. **J31** (#107): Theorem 2.2 and Cor 2.3 at `λ = ω` (C5), Question R\*.
   Corollaries only.

J4's open item 5b should be closed by the owning thread in parallel; it is a
write-up, not a review job. After J24 and J26, Theorem A's chain is fully
refereed except for 5b. J28–J31 bear only on §4 and on the shape of a flat
model.

*Status 2026-12-01:* all six rows (J24, J26, J28, J29, J31, J35) have
reported, and their findings are applied (PR 127 for J24 and J26; this
note's update for the rest).

## 9. Plain-language summary

The CH-compression conjecture says: if an axiom of a certain simple shape
(`Π¹₃`) proves CH, then it also proves that a single real constructs every
real. Five short threads (#90 to #107) were each written as a step towards
it. Read together, they prove one clean conditional statement.

**What is proved, conditionally.** Take a universe where such an axiom holds
and no single real constructs everything. Then the universe must be
"forcing-flat". For some real `r` and some countable length `λ`, there is no
way to find a λ-long run of reals, each new over the ones before it, inside
a forcing extension of any inner model containing `r`. Universes built by
ordinary set forcing always have such runs. So every universe built by set
forcing over some `L[x]` is ruled out, and so are several broader kinds
(locally generic chains, universes with a good base, universes where some
real fails to be definable from each given real).

**What it rests on.** The whole chain has now had an independent check:
the J4 review for the top, and Codex J24 and J26 for the fusion argument
(#90, extended to every length in #95), with their fixes applied. One
small item in J4 is still open: writing out in full why Schilhan's Sacks
iteration is homogeneous (it is in only as a sketch).

**What it does not do.** It does not prove the conjecture. The open
question is whether any universe of the required kind can be forcing-flat.
If one exists, the conjecture is false; if none does, the conjecture
follows. No such universe is known. The known ways of building one by
forcing all fail, at least at the lengths the results reach. One correction to earlier summaries: the flatness comes at
*some* length `λ`, not necessarily `ω`. So the `ω`-only results of #107
exclude only the `ω` case, and a full "no" needs runs of every countable
length.

## Follow-ups (not in the frozen checklist)

1. Close J4 item 5b in `CH-AS-COMPRESSION.md` §7f (write in the
   cone-homogeneity sketch or find a citation), and apply J4 4b and
   "Outside the brief" 1–2 to §§6★, 7o. Owning-thread write-up.
   *Partly done 2026-12-01:* 5b sketch written into §7f (no citation
   found or checked; limit step still not written out); 4b and "Outside
   the brief" 2 applied in §7o. §6★ item 4 not edited.
2. *Done:* J24 and J26 ran (PR 125) and their FIXes are applied (PR 127);
   L6–L8 are retagged [refereed] (Codex J35 item 2).
3. #107 Theorem 2.2 for `λ > ω` (uniform absorption at limits), so that C5
   reaches every countable length. Only relevant if Question F is attacked
   through blocks.
