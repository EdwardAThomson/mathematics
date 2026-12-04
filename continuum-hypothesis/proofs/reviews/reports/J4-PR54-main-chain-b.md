# Codex report J4: PR #54, CH-as-compression main chain (part b)

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](../../README.md).

- Job: J4
- PR: #54   Route to: the thread that owns PR #54 (repairs of the fusion step are owned by PR #84)
- Note: large-numbers/CH-AS-COMPRESSION.md at commit 449a42d01eddc6c1685e6268a3d6127be4a37e59 (main)
- Brief: large-numbers/reviews/CH-AS-COMPRESSION-REFEREE-BRIEF.md, items 4, 5, 6
- Date: 2026-11-30
- Reviewer: a Claude thread session run in place of Codex (run as "a thread for J4"). Paper audit only; not Lean, not a human referee.
- Sources actually read: the note at the pinned commit (§6★, §7c, §7d, §7f, §7o, §7p, §7q, §7r); the brief; the queue; the J1 report `reports/J1-PR54-main-chain-a.md`; `J1-J2-DEPENDENCY-STATUS.md`; the opening of `J1-STRONG-NEW-POSITIVITY-NOTES.md` on PR #84's branch (for the definition of the positivity target only, not audited); J. Schilhan, "Σ¹₃ sets in the Sacks model", arXiv:2506.15308v1, whole paper read through a fetch tool that returned paraphrases plus short exact fragments (Def 2.3, Fact 2.4, Def 2.5, Fact 2.6, Lemma 2.7, Lemma 2.9, Lemma 3.3, Thm 3.4 with proof, Cor 3.5 with proof and the remark after it). Standard facts about countable-support proper iterations (no new reals at stage ω₁; factoring an iteration at a countable stage; ℵ₂-cc of the length-ω₂ Sacks iteration under CH) and about the Shoenfield tree are used **from memory**. Ikegami PP-2009-25 was not re-read; nothing below depends on it.

## Summary

| Item | Result | Verdict | One line |
|---|---|---|---|
| 4a | Thm 41: an iterated perfect set in continuous-fibre form is an `S_λ` condition and the generic lies in its body | HOLDS | It is a pair `(q, λ)` in Schilhan's Def 2.5; Fact 2.6 puts `s̄` into `[q]`. |
| 4b | Thm 41 step 1: "no `q′ ≤ q` has `[q′] ⊆ Y`" | FIX | Only *absolutely* contained `q′` (Shoenfield-tree embedding) are excluded; `M_λ` supplies exactly that kind, so the chain closes after rewording. |
| 4c | Thm 41 step 3: a strongly new `z ∈ [q]` built in `W` from `H` | HOLDS | Correct; at infinite `β` apply `H` to a real coding `(r, z↾β)` via an enumeration of `β`. |
| 4d | Thm 41: does `r` contain everything needed? | HOLDS | `r` must code `λ`, `q` (with its fibre maps), `f` and the parameters; with that, every use is covered. |
| 4e | Corollary of Thm 41: `M_λ` for all countable `λ` ⇒ Lemma G′ | HOLDS | No new reals at stage `ω₁` plus Shoenfield. |
| 5a | Schilhan Cor 3.5 witness gap and the dummy-variable fix (§7f flag 2) | HOLDS | The gap is real but harmless; the dummy-variable fix works, and so does a Shoenfield case split. Theorem 16 needs only sentences, where there is no gap. |
| 5b | Homogeneity of `S^{*ω₁}` inside Schilhan's proof of Thm 3.4 | FIX | Asserted without proof in the source. A cone-isomorphism argument supplies it; the note should state it or cite a proof. |
| 5c | Cor 3.5 applies over an arbitrary ground `W` (as §7f says) | HOLDS | §§2–3 assume nothing about the ground beyond its being a model of ZFC; `V = L` appears only in examples. |
| 6 | Theorem 16: Lemma G′ + Cor 3.5 ⇒ the conjecture | HOLDS | Correct as a conditional implication. Its antecedent, Lemma G′, is not established (J1). |

Counts on the nine summary rows: **7 HOLDS, 2 FIX, 0 FAILS, 0 NOT CHECKED.**

**Overall consequence.** Every implication assigned to J4 survives. The chain
"`M_λ` for all countable `λ` ⇒ Lemma G′ ⇒ conjecture" is sound after the two
FIXes, which are wording and an omitted standard argument, not gaps in the
mathematics. Nothing here repairs J1. The headline conjecture stays **open**:
its only missing input is `M_λ` for infinite countable `λ` (Theorem 50), i.e.
the fusion step that PR #84 is working on.

### Dependency map after J1 and J4

| Claim | Depends on the unrepaired fusion (Lemma 49 / Thm 50)? | Status after J4 |
|---|---|---|
| Theorem 41, as an implication `M_λ` ⇒ `W ≺_{Σ¹₃} W[s̄↾λ]` | **No.** It uses `M_λ` only as a hypothesis and never uses Lemmas 47–49. | Stands alone (4a–4d), with the step-1 wording FIX. |
| Corollary of Thm 41: `M_λ` (all countable `λ`) ⇒ Lemma G′ | **No** as an implication. | Stands alone (4e). |
| Lemma G′ itself | **Yes.** Its only proof route needs `M_λ` for every countable `λ`, which is Theorem 50. | Open. For finite `n`, Thm 41 + Prop 42 would give `W ≺_{Σ¹₃} W[s̄↾n]`, but Prop 42 belongs to J11 and was not checked here. |
| Schilhan Cor 3.5 | **No.** A published theorem about the Sacks iteration over any ground. | Stands alone (5a, 5c), modulo the homogeneity argument (5b). |
| Theorem 16, as an implication G′ ⇒ conjecture | **No.** | Stands alone (6). |
| Headline conjecture (§6★) | **Yes**, through Lemma G′. | Open on this route; not refuted. |

### A weaker antecedent suffices for Theorem 41

The proof of Theorem 41 uses `M_λ` only through steps 1–2. What it needs is the
following, for the fixed `r`, `q` and `Σ¹₂(r)` set `Y ⊆ [q]`:

> **(P_λ)** If `Y ∩ [q]` contains a sequence strongly new over `r`, then some
> `S_λ`-condition `q′ ≤ q` in `W` forces `s̄ ∈ Y`.

Step 1 then reads "no `q′ ≤ q` forces `s̄ ∈ Y`", which is immediate from
`q ⊩ θ(f(ṡ))`. No perfect subset, Shoenfield embedding or `Σ¹₂` clause is
needed. `M_λ` implies (P_λ) (an absolutely contained `q′` forces `s̄ ∈ Y`),
but the converse is not claimed. This is a forcing-positivity statement. It
matches the "some actual iteration condition forcing the sequence into Y"
form in PR #84's positivity notes. So a proof of that positivity target for
all `Σ¹₂(r)` sets and all countable `λ` would be enough for Lemma G′, with no
need to finish the full `M_λ` fusion. (This is an observation about what
Theorem 41 consumes. It is not an audit of #84.)

## Item 4: Theorem 41 (§7o)

### Item 4a: conditions and bodies

**Verdict:** HOLDS
**Where:** §7o, Notation paragraph ("An *iterated perfect set* …") and Thm 41 proof, first sentence ("Some iterated perfect set `q ∈ W` in the generic forces …").
**Finding:** Schilhan's Def 2.5 takes conditions to be pairs `(X, C)` with `C ⊆ λ` countable and `X ⊆ (2^ω)^C` nonempty closed such that every fibre tree `T_{X,x̄}` (for `α ∈ C`, `x̄ ∈ X↾α`) is perfect. The order is `(Y, D) ≤ (X, C)` iff `C ⊆ D` and `Y↾C ⊆ X`. Fact 2.6 says `i_λ` is a dense embedding into the countable-support iteration, gives continuous reading of names below any condition, and characterises genericity by `s̄↾C ∈ X` for the conditions met.

A set `q` in the note's continuous-fibre form (perfect tree `q₀`, then trees `q_β(z↾β)` depending continuously on `z↾β`) is closed in `(2^ω)^λ`. Every partial sequence in `[q]↾β` extends to a full member by choosing points in nonempty fibres, so `T_{[q], x̄} = q_β(x̄)` is perfect. Hence `([q], λ)` is a condition, since `λ` is countable. For a condition in the generic filter, `s̄ ∈ [q]`, by Fact 2.6. Conversely, Fact 2.6 gives `(Y, D)` and `f` with `i_λ(Y, D) ⊩ ẋ = f(s̄↾D)`. For countable `λ` one may take `D = λ` by extending with full fibres. The continuous-fibre conditions are dense (the note's "standard continuous-reading facts"); Theorem 41 needs only that the conditions it produces are conditions, which is shown above.
**Consequence:** Supports steps 1 and 4 of Theorem 41 and the referee check §7r(3).
**Confidence:** high for "is a condition and captures the generic"; medium for density of the continuous-fibre form, which I did not re-derive (it is not needed for the direction used).

### Item 4b: step 1 needs absolute containment

**Verdict:** FIX
**Where:** §7o, Thm 41 proof, step 1 ("No iterated perfect `q′ ≤ q` has `[q′] ⊆ Y`. Otherwise `q′` would force `s̄ ∈ Y` (the inclusion is absolute)").
**Finding:** `[q′] ⊆ Y` for a `Σ¹₂` set `Y` is a `Π¹₃` statement about the code of `q′`, and `Π¹₃` statements are not in general upward absolute. So "the inclusion is absolute" is not true of plain inclusion, and step 1 as written claims more than it proves. What *is* absolute is inclusion witnessed by an embedding of `q′` into the Shoenfield tree `T ∈ L[r]` of `Y`. A branch of `T` always projects into `Y`, in any outer universe. `M_λ` (§7o, "Moreover …") delivers exactly such a `q′`, and step 2 applies `M_λ` contrapositively. So the logic closes once step 1 is restricted to absolutely contained `q′`. Prop 43's proof in §7p already notes this ("use the version … with 'absolutely contained', which is what Theorem 41's step 1 actually uses"). Theorem 41 itself was never updated.
**Fix:** Replace step 1 with: "1. No iterated perfect `q′ ≤ q` has `[q′] ⊆ Y` *absolutely*, meaning via an embedding into the Shoenfield tree of `Y`. Such an embedding gives `[q′] ⊆ Y` in `W[s̄↾λ]`, so `q′ ⊩ s̄ ∈ Y`, contradicting `q′ ≤ q ⊩ θ(f(ṡ))`." Better still, state step 1 as "no `q′ ≤ q` forces `s̄ ∈ Y`" and weaken the antecedent to (P_λ) above.
**Consequence:** Wording only. Theorem 41's conclusion and the corollary are unaffected.
**Confidence:** high.

### Item 4c: building a strongly new `z ∈ [q]` in `W`

**Verdict:** HOLDS
**Where:** §7o, Thm 41 proof, step 3 ("`H` holds in `W`, so we can build a strongly new `z ∈ [q]` in `W` …").
**Finding:** At stage `β` the fibre tree `q_β(z↾β)` is computed from `r` and `z↾β`, and so is the canonical homeomorphism `h: 2^ω → [q_β(z↾β)]` and its inverse. If `z_β = h(y_β)` were in `L[r, z↾β]`, then so would be `y_β = h⁻¹(z_β)`. So `z_β ∉ L[r, z↾β]`, as claimed. For infinite `β`, `H` is about single reals. Fix in `W` a bijection `e: ω → β` and let `t` code `r`, `e` and `⟨z_{e(n)}⟩_n`. Then `L[r, z↾β] ⊆ L[t]`, and `H` gives `y_β ∉ L[t]`. The recursion has length `λ < ω₁^W` and uses choice in `W`, and at limit `β` nothing is chosen. Every coordinate lies in its fibre, so `z ∈ [q]` because `[q]` is closed. The construction never leaves `W`, which is the point of the route: it does not matter whether intermediate models satisfy `H`.
**Consequence:** Step 3 is sound for every countable `λ`.
**Confidence:** high.

### Item 4d: the parameter `r`

**Verdict:** HOLDS
**Where:** §7o, Thm 41 proof ("This is `Σ¹₂(r)`, where `r` codes `q`, `f` and the parameters").
**Finding:** Here is every place a parameter is used. (i) `Y` is `Σ¹₂` in the codes of `q`, `f` and the real parameters of `θ`. (ii) `M_λ` needs `q` coded in `L[r]`. (iii) Step 3 computes the fibre map `β, u ↦ q_β(u)` from `r`. (iv) "Strongly new over `r`" in step 3 must be the same `r` as in `M_λ`. For `λ ≥ ω`, a real code of `q` already contains a code of the order type `λ` (a relation on `ω`), so `L[r]` sees `λ` as an ordinal and (ii)–(iii) make sense. Nothing else is used. Adding more to `r` is harmless: it only strengthens "strongly new", which step 3 still achieves.
**Fix:** None required. Optionally write "`r` codes `λ`, `q` with its fibre maps, `f`, and the real parameters of `θ`".
**Consequence:** None.
**Confidence:** high.

### Item 4e: the corollary to Lemma G′

**Verdict:** HOLDS
**Where:** §7o, "**Corollary.** If `M_λ` holds for every countable `λ` …".
**Finding:** Let `∃x ψ(x, a)` with `ψ` `Π¹₂` and `a ∈ W` hold in `W[s̄↾ω₁]`. The countable-support iteration of proper forcings of length `ω₁` adds no reals at stage `ω₁` (from memory, standard), so the witness `x` lies in `W[s̄↾λ]` for some countable `λ`. Shoenfield gives `W[s̄↾λ] ⊨ ψ(x, a)`, and `s̄↾λ` is `S_λ`-generic over `W`. Theorem 41 for this `λ` gives `W ⊨ ∃x ψ(x, a)`. The upward direction is Shoenfield. So `W ≺_{Σ¹₃} W[s̄↾ω₁]` with real parameters from `W`, which is more than Lemma G′ asks for (sentences).
**Consequence:** Lemma G′ follows from `M_λ` for all countable `λ` in `W`. Only `W` needs to satisfy `M_λ`, not "every universe of `H`" as the corollary is worded.
**Confidence:** high.

## Item 5: Schilhan Cor 3.5 (§7c, §7f)

### Item 5a: the witness gap and the dummy-variable fix

**Verdict:** HOLDS
**Where:** §7f, flag 2 ("The proof of Cor 3.5 produces *a* new witness, not the given real. It is repaired by applying Theorem 3.4 to `φ(x)` with a dummy variable.").
**Finding:** Schilhan's Thm 3.4 is about *new* witnesses. For `φ(v)` `Σ¹₃(r)`, `r ∈ V`, the statement "some `x ∈ V[s̄] ∖ V` satisfies `φ`" is equivalent to "some `x ∈ V[s̄↾ω₁] ∖ V` satisfies `φ`". The proof of Cor 3.5 takes a real `x ∈ V[s̄↾ω₁]` with `V[s̄] ⊨ φ(x)`, places `x` in `V[s̄↾α]` for some `α < ω₁`, and applies Thm 3.4 over `V′ = V[s̄↾α]` to the tail. Read literally, Thm 3.4 about the free variable of `φ` would reflect *some* new real, not `x`. That is the gap, and §7f has it right.

The fix: put `ψ(v) :≡ φ(x) ∧ v = v`, a `Σ¹₃(x)` formula with `x ∈ V′`. When the tail is nontrivial, `V[s̄]` contains a real not in `V′`, and that real satisfies `ψ`. Thm 3.4 then gives a new real in `V′[tail↾ω₁] = V[s̄↾(α+ω₁)] = V[s̄↾ω₁]` satisfying `ψ`, so `V[s̄↾ω₁] ⊨ φ(x)`. When the tail is trivial, the claim is vacuous. A second repair, with no dummy: write `φ(x) = ∃w χ(x, w)` with `χ` `Π¹₂`. If some witness `w` lies in `V′`, then Shoenfield gives `V′ ⊨ χ(x, w)`, and upward absoluteness carries it to `V[s̄↾ω₁]`. Otherwise `w` is new over `V′`, and Thm 3.4 applies to `χ(x, ·)` directly. The factorisation of the iteration at `α` (the tail is the countable-support Sacks iteration of the remaining length over `V′`) is standard (from memory) and is also used in Schilhan's own proof.

**Relevance to the chain.** Theorem 16 applies Cor 3.5 only to the parameter-free `Π¹₃` sentence `σ`. For a sentence `∃w χ(w)` the same Shoenfield/new-witness split closes the argument directly, so the gap is not on the critical path in any reading.
**Consequence:** Cor 3.5 may be used as the note uses it.
**Confidence:** high.

### Item 5b: homogeneity of `S^{*ω₁}`

**Verdict:** FIX
**Where:** §7f, "How Theorem 3.4 works", third bullet ("Homogeneity is asserted in the paper without proof.").
**Finding:** The note correctly records that Schilhan's proof of Thm 3.4 ends with "`S^{*ω₁}` is homogeneous, so if any condition forces a new real satisfying `φ(v)`, so does the trivial condition", with no proof. Cor 3.5, and therefore the last step of Theorem 16, depends on this. The note relies on it without supplying an argument. The statement is true. What the proof needs is only this: a sentence with ground parameters that is forced by one condition is forced by every condition. That follows from *cone homogeneity*: every condition has an extension whose cone is isomorphic to a dense subposet of the whole forcing.
**Fix:** Add the following sketch to §7f, marked [paper]. Take `(X, C)` with continuous fibres; these are dense by Fact 2.6. Build, by recursion along `C` (countable), the fibre-wise canonical homeomorphism `Φ: (2^ω)^C → X`, with `Φ(z)_β = h_{Φ(z)↾β}(z_β)`, where `h_u` maps `2^ω` onto the fibre over `u`. `Φ` is continuous in the earlier coordinates. Extend it by the identity on coordinates outside `C`. Then `Φ` carries closed sets with perfect fibres to closed sets with perfect fibres, preserves the order, and so gives an isomorphism from the dense set of continuous-fibre conditions to the dense set of continuous-fibre conditions below `(X, C)`. If `p ⊩ Φ₀` for a sentence `Φ₀` with parameters in `V` (here "a new real satisfies `φ`"), then for any `q`, pick continuous-fibre `p′ ≤ p` and `q′ ≤ q`. Their cones are isomorphic, isomorphic cones produce the same generic extensions, and `Φ₀` mentions only ground objects. So `q′ ⊩ Φ₀`. Hence `Φ₀` is forced densely, hence by `1`. If the owning thread prefers a citation, look for one in the iterated-Sacks literature (Baumgartner–Laver; Kanovei's iterated perfect sets); I did not check one.
**Consequence:** Cor 3.5 stands, with this argument written in. Without it, the note leans on an unproved sentence of the source.
**Confidence:** medium. The construction is routine, but I did not write out closedness of `Φ`'s image at limit coordinates of `C` in full.

### Item 5c: Cor 3.5 over an arbitrary ground `W`

**Verdict:** HOLDS
**Where:** §7f, "Nothing about the ground model beyond ZFC is used. So Theorem 3.4 and Cor 3.5 hold over our `W`."
**Finding:** In the source, §§2–3 have no standing assumption on the ground model. Def 2.3 says only "an inner model", and Fact 2.4, Lemma 2.9, Thm 3.4 and Cor 3.5 are stated for arbitrary `V` and arbitrary `λ`. `V = L` occurs only in examples: the remark after Cor 3.5, the `Σ¹₄` optimality paragraph, and the example after Lemma 3.6. The proof of Thm 3.4 uses Lemma 3.3 (re-indexing by order type), Lemma 2.7 for `Σ¹₁`/`Π¹₁` only, Borel uniformisation, Shoenfield and homogeneity (5b). None of these depends on the ground. CH is not needed for Cor 3.5. It is needed in Theorem 16 for a different reason (see 6).
**Consequence:** Theorem 16 may apply Cor 3.5 with `V = W ⊨ σ + H`.
**Confidence:** high, given that the source was read through paraphrase plus short quotes rather than in full facsimile.

## Item 6: Theorem 16 (§7c)

**Verdict:** HOLDS
**Where:** §7c, "**Theorem 16** [paper, from the checked results]. Lemma G′ implies the conjecture." and its proof.
**Finding:** Here is the argument in full. Suppose ZFC + `σ` ⊢ CH, with `σ` a `Π¹₃` sentence, and that ZFC + `σ` + `H` is consistent; let `W` be a model. (Formally: Lemma G′ must be a theorem of ZFC + `H` about the forcing relation, and the argument runs with Boolean-valued models or countable transitive models of large finite fragments. This is the usual meta-argument and is fine.)

1. `W ⊨ CH`. So the length-`ω₂` countable-support Sacks iteration over `W` is proper and `ℵ₂`-cc (from memory, Baumgartner–Laver), preserves cardinals and adds `ℵ₂` reals. Hence `W[s̄] ⊨ ¬CH`.
2. `s̄↾ω₁` is generic for the length-`ω₁` iteration over `W`. Lemma G′ is used only in the direction "`Π¹₃` up": `σ` holds in `W`, hence in `W[s̄↾ω₁]`. This is the nontrivial direction, since `Σ¹₃` sentences always go up by Shoenfield.
3. Cor 3.5 over `V = W` with `λ = ω₂` gives `W[s̄↾ω₁] ≡_{Σ¹₃} W[s̄]`, so `W[s̄] ⊨ σ + ¬CH`. That contradicts ZFC + `σ` ⊢ CH.

Hence ZFC + `σ` ⊢ `¬H`, that is, `∃r (ℝ ⊆ L[r])`. Only a parameter-free sentence is moved, so neither the witness gap (5a) nor the parameter clause of Theorem 41 matters here.
**Consequence:** The conjecture follows from Lemma G′ (for models of `σ + H`). The tag "[paper, from the checked results]" is fair for the implication. It must not be read as "the conjecture is proved", and the current §6★ already says so.
**Confidence:** high.

## Outside the brief

1. **§6★ item 4 and the dependency status file can now be updated.** They say "The implication steps in items 1–2 have their own J4 assignment and are not certified by J1." After this report: Theorem 41 (with the 4b rewording) and Theorem 16 are independently reviewed as implications, and Cor 3.5 is reviewed with the 5b homogeneity sketch. The single open input on the route is `M_λ`, or the weaker (P_λ), for infinite countable `λ`.
   **Fix:** The owning thread should edit §6★, §7o step 1, §7f and `J1-J2-DEPENDENCY-STATUS.md` accordingly. This report does not edit notes.
   **Confidence:** high.

2. **Corollary wording.** "If `M_λ` holds … in every universe of `H`" is stronger than needed. Lemma G′ for `W` needs `M_λ` (or (P_λ)) only in `W` itself, for the reals `r` arising in Theorem 41's proof. Theorem 16 needs Lemma G′ only for models of `σ + H`.
   **Confidence:** high.

3. **Not checked here.** Theorem 23 ("equivalently, ZFC + ¬CH and ZFC + `H` prove the same `Σ¹₃` sentences"), Prop 42 (finite `n`, J11), Prop 43 (J11), and anything in PR #84.
