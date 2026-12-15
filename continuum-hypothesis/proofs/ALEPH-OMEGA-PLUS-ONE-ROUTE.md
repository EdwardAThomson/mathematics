# Towards a Π²₁ route to c = ℵ_{ω+1}

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](./README.md).

Date: 2026-12-03. Thread "Attack the ℵ_{ω+1} continuum route".
Checklist (frozen, 3 passes): ALEPH-OMEGA-PLUS-ONE-ROUTE-CHECKLIST.md.
Master status: line 1 of CH-MASTER-STATUS.md, §7 item
"Attack c = ℵ_{ω+1}".

Inputs: the #121 note
[reviews/ALEPH-OMEGA-SUCCESSOR-BUNDLED-CODING-NOTES.md](reviews/ALEPH-OMEGA-SUCCESSOR-BUNDLED-CODING-NOTES.md)
(§§5–6), its referee report
[reviews/reports/J37-aleph-omega-successor-coding.md](reviews/reports/J37-aleph-omega-successor-coding.md)
("Outside 2"), the #117 note
[reviews/FINITE-ALEPH-QUOTIENT-INDUCTION-NOTES.md](reviews/FINITE-ALEPH-QUOTIENT-INDUCTION-NOTES.md)
(§§4, 5, 8, 8a), the J36 report, and #113
[reviews/J2-COHERENT-CERTIFICATE-GUARD-NOTES.md](reviews/J2-COHERENT-CERTIFICATE-GUARD-NOTES.md) §§4–5.

Notation: θ_i = ω_i, μ = ℵ_ω, I = ℵ_{ω+1}, all computed in L (and kept by
every forcing below). Status words as in the master status. Everything here
is **paper**, author-checked only, unless it says otherwise.

> **Update 2026-12-05 (J38 fixes applied).** This note and Lemma M were
> AI-refereed once in J38
> ([reviews/reports/J38-aleph-omega-plus-one-route.md](reviews/reports/J38-aleph-omega-plus-one-route.md)):
> 0 FAILS, 2 FIXes. FIX A is applied in §4.1 (Payload_ω) and §4.2: the
> branch witness must meet every level below ω₁. The report's "Outside 2"
> (stale r₀ text in §§4.1, 4.3) is applied as banners. FIX B is in the
> Lemma M note §3.5. "Refereed" here means checked by an AI model, not by
> a human mathematician.

## 0. Result in one paragraph

The §6 obstructions of #121 do not block the route. They block the
*literal* transfer of the finite design, where every tree node has its own
stationary target in the host just below the continuum. §1 states exactly
what a marker system has to do, and proves that the positive half (the
killing clubs) cannot be dropped. §2 proves two counting limits on markers.
Markers on ground hosts below I carry at most μ independent bits
(Proposition 2.1). In L there is no family of I sets of size ℵ₁ in μ with
countable pairwise intersections (Proposition 2.2). §3 gives a design that
meets both limits: **branch-chunk markers**. One generic Z ⊆ μ (a Cohen
subset with countable conditions) is pinned by stationary kills at every
finite host ω_{n+1}. The I·ω Suslin trees are read from Z along the
countable branches of the tree ∏ ω_{i+1}. These are the branches that
defeated a.d. coding at base μ in #121 §6(d); here they are a resource,
because μ^ω = I. Lemma 3.2 (proved) shows that any finitely many of these
trees are mutually generic. §4 writes the sentence σ^{(ω+1)} and proves in
ZFC that σ^{(ω+1)} ∧ c ≥ ℵ_{ω+1} implies c = ℵ_{ω+1}, and that this
conjunction is Π²₁ (Theorem 4.2). Consistency follows from the M-design in the [Lemma M note](LEMMA-M-ALEPH-OMEGA-PLUS-ONE.md)
and the stage-1 iteration. Together these give the Π²₁ route at ZFC
consistency strength in Corollary 4.3. The [second referee report](reviews/reports/ALEPH-OMEGA-PLUS-ONE-SECOND-REFEREE.md)
records the additions to the chunk map definition and the Suslin preservation proof.

## 1. Pass 1: what a marker system must do

### 1.1 The template

All the finite routes (#113 for ℵ₄, #117 §8a for ℵ_n) use a sentence of the form

```
σ :≡ ∀U ∀J ∀x ∃s ∀D [ Valid(U) → (Align(U,J) ∧ Payload(U,x,s) ∧ Meets(U,s,D)) ]
```

Lemma 23 moves ∃s∀D into one universal set-of-reals block, so σ is Π²₁. The
point to notice is this. **The only existential object is the real s**,
together with whatever the matrix can compute from s using number and real
quantifiers over the labels of a valid U. Anything else is universally
quantified, either as a challenge (D) or as a guarded structure (U, and in
#121 the transcript K). A Π²₁ sentence cannot have an existential
set-of-reals quantifier anywhere in its matrix. Lemma 23 only moves an
existential *real* past a universal set of reals.

The ZFC upper bound (#113 §5) needs one fact: **at each block α, all valid
certificates read the same trees.** Then two reals at the same least block
would need a branch and a specialising map on one tree, which is
impossible. The trees are read from a marked set. So the marked set at α
must be pinned by properties that the certificate can check from both
sides:

- *negative side* (node unmarked ⇒ target stationary): a Π clause, checked
  by the universal D. This side is free.
- *positive side* (node marked ⇒ target nonstationary): an existential
  club. It must be **decodable from the real s**.

### 1.2 The positive side cannot be dropped

**Proposition 1.1.** Weaken σ⁽ⁿ⁾ (#117 §8a) or σ_L-style sentences so that
a certificate only claims a marked set M and checks the negative side
(every target outside M meets every club). The result no longer implies
c ≤ I. It holds in a ccc extension of L satisfying MA + c = ℵ_{ω+2}.

*Proof sketch.* In that model no ground target is killed, because ccc
forcing preserves stationarity at the hosts. So every M passes the
negative test. A valid U exists because c ≥ I, and alignment passes because
the cardinals are those of L. For each x, take block 0 and choose M so that
the trees read from M are ground ω₁-trees of the required kind: a special
Aronszajn tree of L where Δ(x∗y) asks for "special", and a tree with a
cofinal branch elsewhere. Their witnesses (a specialising map, a branch)
are subsets of ω₁ in L. By MA_{ℵ₁} (Solovay), they are coded by reals
against the ground a.d. family. So every x has a certificate, and σ' holds
with c = ℵ_{ω+2}. ∎ (Confidence: high. The construction only uses the shape
of the template.)

So every marker needs a positive witness that the real s can decode.

### 1.3 Settling §6(c)'s premise (J37 "Outside 2")

#121 §6(c) assumes that witnesses have size ≤ μ. Here is the corrected
statement. **Witnesses must be decodable from one real by a decoder the
matrix can check.** Two decoders are available.

(a) **Ground a.d. chains** (#113, #117, #121). The decoder goes up through
bounded-intersection steps at regular bases θ_i, using ground L families,
bundled countably as in #121. It recovers subsets of μ, and nothing of size
I: going from μ to I would need an a.d. step with base μ, and that is
#121 §6(d)'s obstruction. Under this decoder the premise of §6(c) is right:
positive witnesses must have size ≤ μ. In particular a club in I is too big.

(b) **Relative constructibility.** Let U′ range universally over valid
labellings of L_λ[s], guarded exactly as #113 guards L_λ. Then anything in
L[s] can be "decoded" from s, including clubs in I, at no cost in
quantifiers: ∀U′ (Valid_s(U′) → Test). Valid U′ exist whenever c ≥ λ. Under
this decoder the premise of §6(c) is **false**. But using (b) for clubs in
I would need a real s with a club through I∖S_ξ in L[s]. That is Jensen
coding of a subset of I over L[G], and it would also have to preserve
stationarity of the unkilled targets in I and Suslin trees. I do not know
such a coding (see §5, Shelah–Stanley), and this note does not use (b).

**Requirement list for a marker system** (used in §§2–3):

- (R1) I·ω·ω₁ tree nodes, each read by a ground (L_I-definable) rule;
- (R2) the reading depends only on marker states that are pinned two-sided:
  negative state by a Π clause, positive state by a witness decodable under (a);
- (R3) the forcing can realise generic Suslin trees (finite products
  Suslin) through those states, and preserve all cardinals;
- (R4) the kills happen in stage 0 (before c grows), as in #117, and
  stage 1 is ccc.

## 2. Two counting limits

**Proposition 2.1 (host capacity).** Work in an outer model W of L with the
same cardinals and cofinalities. Let a marker be a pair (h, S) in L, where
S ⊆ h, h is an ordinal of L-cofinality κ, and κ is regular uncountable with
κ < I. Let its state be "S is stationary in h". Then all such markers
together carry at most μ independent states. If κ = ω, the state is
constant.

*Proof.* Let e_h : κ → h be the L-least normal cofinal map. A club in h
meets ran(e_h) in a club of its image, so S is stationary in h iff
e_h⁻¹[S] is stationary in κ, in W as in L. So the state depends only on the
pair (κ, e_h⁻¹[S]). That pair lies in ⋃_{κ<μ} P(κ)∩L, which has size μ
(GCH in L). For κ = ω, see #121 §6(a). ∎

So a marker system on hosts below I carries μ bits, not I. #121 §6(b)
counted *distinct-index* systems. 2.1 covers patterns too: whatever the
pattern, the information is a function of a μ-sized state. A marker system
for I independent bits would need host cofinality I, which means
decoder (b). So under decoder (a), the I trees must be **derived** from a
μ-sized marker state Z.

**Proposition 2.2 (no ℵ₁-windows in L).** Assume ω_n^{ℵ₁} < μ for every n
(true in L). Then every family F ⊆ [μ]^{ℵ₁} with pairwise countable
intersections has |F| ≤ μ.

*Proof.* For A ∈ F pick n with |A ∩ ω_n| = ℵ₁. The map A ↦ (n, A ∩ ω_n)
is injective, because two distinct members meet in a countable set. Its
range lies in ⋃_n [ω_n]^{ℵ₁}, which has size Σ_n ω_n^{ℵ₁} = μ. ∎

So the obvious way to derive trees, where tree (α,k) is Z read on its own
ℵ₁-sized window of slots, fails in L. The windows would have to overlap
uncountably, and then the trees are correlated. §3 instead reads each tree
bit from a **countable** chunk, and there are μ^ω = I countable chunks.

## 3. Pass 2: branch-chunk markers

### 3.1 The data (in L)

- **Nodes.** N_n = ∏_{i<n} ω_{i+1} for n ≥ 1, N = ⋃_{n≥1} N_n, |N| = μ.
  Branches f ∈ ∏_{i<ω} ω_{i+1}. There are μ^ω = I branches (König + GCH).
- **Chunks.** Write Tail = ∏_{1≤i<ω} ω_{i+1}, and let e : I × ω → Tail be the
  following bijection, defined over L_I. Order Tail by the standard
  stage-respecting canonical constructible well-order. Each branch and
  its predecessor segment, with the inherited order and its ordinal
  enumeration, have L-hereditary size at most μ and belong to L_I.
  All predecessors of a branch appearing at a stage below I lie in a
  constructible level below I. Thus every proper initial segment has
  order type below I. Since Tail has size I in L, its order type is I.
  Define e(α,k) as the branch at rank ω·α+k, a bijective indexing of I
  by I × ω. The local rank test asks for an ordinal enumeration of all
  predecessors. The forcing and the certificate use this same definition.
  For γ < ω₁
  let b^{α,k}_γ = ⟨γ⟩⌢e(α,k), and let the chunk
  B^{α,k}_γ = {b^{α,k}_γ↾n : n ≥ 1} be its set of nodes.
  Chunks with different γ are disjoint, since their first coordinates
  differ. Chunks with the same γ and different (α,k) share only a finite
  common prefix.
- **Slots and targets.** A node t ∈ N_n is a slot at host h(t) = ω_{n+1}.
  Its target S_t ⊆ ω_{n+1} ∩ cof(ω_n) is taken from an L-least family of
  ω_{n+2} stationary sets with pairwise bounded intersections (◇ coding, as
  #117 §8 does at μ). Since |N_n| = ω_n, there are enough targets. Every
  target lives in cofinality ≥ ω₁, so the kill posets below are countably
  closed.
- **Trees.** Given Z ⊆ N, set X_{α,k}(γ) = 1 iff Z ∩ B^{α,k}_γ is infinite.
  T_{α,k} is the Jech tree decoded from X_{α,k} through the L-least dense
  isomorphism between Add(ω₁,1) and Jech's forcing (both countably closed,
  of size ℵ₁ under CH in L).

### 3.2 Mutual genericity (proved)

**Lemma 3.2 (chunk lemma).** Let Z be Add(ω₁, N)-generic over L, with
countable partial functions N → 2 as conditions. Then for distinct
(α₁,k₁), …, (α_m,k_m), the tuple (X_{α_1,k_1}, …, X_{α_m,k_m}) is
Add(ω₁,1)^m-generic over L. Hence the trees T_{α_i,k_i} are mutually
Jech-generic, and every finite product of distinct T_{α,k} is Suslin in
L[Z].

*Proof.* Write B^i_γ for B^{α_i,k_i}_γ. For a condition q let
Γ(q) = {γ : dom q contains a node with first coordinate γ}, a countable
set. Let D be the set of q such that B^i_γ ⊆ dom q for all i ≤ m and
γ ∈ Γ(q). D is dense: covering these countably many countable chunks adds
only nodes with first coordinates already in Γ(q), so Γ does not grow. For
q ∈ D, q decides X_i(γ) for every γ ∈ Γ(q). Let π(q) be the condition
(i,γ) ↦ that value, for γ ∈ Γ(q). π is order-preserving.

π is a projection on D. Let u ≤ π(q) in the product, with new first
coordinates γ ∉ Γ(q). The chunks B^1_γ, …, B^m_γ miss dom q. They pairwise
share only a finite prefix. Past the last divergence level, each has an
infinite private tail. Set every node of the private tail of B^i_γ to u's
value at (i,γ), or to 0 where u is silent, and set the shared prefix to 0.
The result q′ ∈ D has π(q′) ≤ u. So the image of the generic is generic
for the product. Jech forcing ≅ Add(ω₁,1) on a dense set, so Jech's
argument makes the finite tree product Suslin in the intermediate
extension by the tuple.

Let H be the generic for Add(ω₁,1)^m. In L[H], the quotient consists
of q ∈ D with π(q) ∈ H. A descending ω-sequence (q_n) in the quotient
belongs to L, since Add(ω₁,1)^m adds no countable sequences of
ordinals and D has a ground well-order. Its union q belongs to D:
each γ in Γ(q) already occurs in some Γ(q_n), where all the relevant
chunks were covered. Hence π(q) = ⋃_n π(q_n). This is a ground countable
assignment compatible with the generic bits. For such an assignment a,
conditions extending a or incompatible with a form a ground dense set,
so a belongs to H. Thus q lies in the quotient and extends every q_n.
Countably closed forcing preserves Suslin trees, so the finite product
remains Suslin in L[Z]. ∎

(Confidence: high for the combinatorics. The step "Add(ω₁,1)^m-generic ⇒
the decoded trees have Suslin products" is the standard Jech-tree fact that
#97 and #117 §7 use.)

The trees T_{α,k} (α < I, k < ω) are therefore I·ω mutually generic Suslin
trees. Each is read by a ground rule from Z restricted to ℵ₁ countable
chunks. **Z is a subset of μ. No coding step with base μ is used**: the
countable branches only *read* Z. They never protect or avoid anything.
This is the difference from #121 §6(d).

### 3.3 The original stage-0 plan

> **Update 2026-12-03 (thread "Prove Lemma M for the ℵ_{ω+1} route").**
> Lemma M is proved on paper, for a reorganised stage 0 (the "M-design"):
> ground kill posets switched on by Z, one cascade per node coding its kill
> club, and Z ∩ N_α packed into the block payload in stage 1. See
> [LEMMA-M-ALEPH-OMEGA-PLUS-ONE.md](LEMMA-M-ALEPH-OMEGA-PLUS-ONE.md). Its §4.1
> changes the decoding inside s and Transcript in §4.1 below; the
> quantifier shape and Theorem 4.2 are unchanged. The text below is the
> original statement.

Stage 0 over L is R ∗ K ∗ H:

- R = Add(ω₁, N): countably closed, ℵ₂-cc, size μ^ω = I.
- K = ∏_{t∈N} K_t. Each K_t is an R-name, local to the single bit Z(t): if
  t ∈ Z, shoot a club through ω_{n+1} ∖ S_t with closed bounded conditions
  of size ≤ ω_n; otherwise K_t is trivial. Support is ≤ ω_n at level n, with
  full support across the countably many levels. Each K_t is
  < ω_n-closed (sups of shorter sequences have cofinality < ω_n, so they
  miss S_t), and in particular countably closed.
- H is the #121 countable bundle of persistent-side cascades, taken as
  names over R ∗ K in the ground product (the #117 way, not over the
  extension). It codes A = (Z, ⟨club_t : t ∈ Z⟩) ⊆ μ down to ω₁. Then
  one σ-centered a.d. step codes A by a real r₀.

**Lemma M (open).** Stage 0 is countably closed (true by construction),
preserves all cardinals and cofinalities, kills S_t exactly for t ∈ Z,
keeps S_t stationary for t ∉ Z, and keeps every finite product of distinct
T_{α,k} Suslin.

What Lemma M needs, compared with what exists:

| Part | Existing argument | New here |
|---|---|---|
| ω₁, no new ω-sequences, I kept | #121 §4 (König), since stage 0 is countably closed | none |
| ≥ I⁺ | dense suborder of size μ^ω = I (#121 §2 count with K added: ∏_n ω_{n+2} = I) | count to be written |
| each θ_j, j ≥ 2 | #117 §3 term projection for the upper part (kills at hosts > θ_j are < θ_j-closed; H at bases ≥ θ_j) + #117 §4 signatures for the lower quotient | **a kill host at θ_j itself at every cut**; #117 had one kill host, at the top |
| kills at host θ_j: θ_j regular, S_t stationary for t ∉ Z | #117 §5 (safe models of size K = θ_{j−1}, master condition, μ-cc by reflection), with local low poset of size 2 | run §5 at every j, with the other hosts' layers present above and below |
| trees Suslin | R-quotient countably closed (#97 / #117 §7) + Lemma 3.2 | quotient argument with K and H as names |
| GCH-dependent counts in H | #117 normalises stems to ground (L) objects, avoiding 2^{ω₁} = I in the extension | same, with countably many cascades (#121 §3 count in L) |

The new point is that every finite cut j has both a #117 §4 part (lower
quotient chain condition) and a #117 §5 part (the kill host θ_j). In #117,
only the top cut had a kill host. I see no obstruction. The two arguments
work at different layers, and the kills are local to one bit of Z. But the
interaction is a real proof obligation, and I do not claim it.

### 3.4 Stage 1

Stage 1 is #112's finite-support ccc iteration, of length I = ℵ_{ω+1}. #117
§8a lists what it uses: I regular; I^ω = I (it holds in L, and stage 0 adds
no ω-sequences); iterand labels from a ground set of size ℵ₁; host
regularity ≥ ω₂ for club survival (every host ω_{n+1}, n ≥ 1, qualifies);
and Suslin finite products of the unused trees. Each scheduled x gets a
block α. Its payload real codes the switch witnesses (specialise or branch
T_{α,k} according to Δ(x∗y)), a subset of ω₁. This gives c = I. The marker
pattern survives because ccc forcing preserves stationarity, and kills
stay kills. Hoffelner (arXiv 2506.12393, Thm 1.3) runs a finite-support
iteration of length κ over L with Suslin-tree switches and a.d. coding, for
every regular κ, so ℵ_{ω+1} is included as stated. I read this as evidence
that stage 1 at length ℵ_{ω+1} is not the hard part. It does not prove
stage 1 here.

## 4. Pass 3: the certificate

### 4.1 The sentence σ^{(ω+1)}

> **M-design (J38 Outside 2).** Under the M-design of Lemma M §4.1 there is
> no marker real r₀: s carries Z′_α = Z′ ∩ N_α and the coding witnesses
> Y′_t in the payload real R_x, and Transcript reads them from there. Read
> "r₀ decodes" below as "R_x decodes". Nothing else in this section changes.

Ground data, read over H = L_I as in #113 §2 and #117 §8a: the a.d. family
⟨a_ξ : ξ < ω₁⟩; the #121 bundle families B_(i,η); the targets S_t (t ∈ N);
the chunk map e; the Jech decoding.

```
σ^{(ω+1)} :≡ ∀U ∀J ∀x ∃s ∀(K,D) [
   Valid_ω(U) → ( Align_ω(U,J) ∧ (Transcript(U,s,K) → Payload_ω(U,x,s,K)) ∧ Meets_ω(U,s,K,D) ) ]
```

- **Valid_ω(U):** #113's guard with a real-coded ω-sequence of labels for
  all finite uncountable L-cardinals, μ and I. (This is #121 §5, refereed
  as a sketch in J37 5d.)
- **Align_ω(U,J):** J codes no injection θ_j → θ_{j−1} (for all j ≥ 1) and
  none I → μ. Universal J forces the labels to be the ambient ℵ_j and
  ℵ_{ω+1}.
- **s** codes: a label of a block α < I, a partner y, a payload real R_x
  (switch witnesses, a subset of ω₁ via a_ξ), and a marker real r₀.
- **Transcript(U,s,K):** #121 §5's universal transcript. Under it, r₀
  decodes a set Z′ ⊆ N and clubs ⟨C_t : t ∈ Z′⟩. Uniqueness: J37 item 5c.
- **Payload_ω:** for every t ∈ Z′ ∩ N_α, where N_α is the union of α's
  chunks, C_t is club in h(t) and disjoint from S_t. Read X_{α,k} and
  T_{α,k} from Z′ by §3.1. The switch witnesses decoded from R_x
  specialise T_{α,k} for k ∈ Δ(x∗y) and, for k ∉ Δ(x∗y), are
  branches b with a node b(ξ) on level ξ of T_{α,k} for **every ξ < ω₁**
  (an uncountable chain; #113 §4 states the same test as "linearly
  ordered and unbounded in height κ₁"). This clause is J38 FIX A: without
  it the pinned set could decode a tree of countable height, which can
  carry both a specialising map and a branch through all its levels.
- **Meets_ω:** D is read on labels as a sequence ⟨D_n ⊆ ω_{n+1}⟩. For every
  t ∈ N_α ∖ Z′ at level n, if D_n is club then D_n meets S_t.

Every clause uses number and real quantifiers over labels only. The
existential is the single real s. Lemma 23 (#113 §4) moves ∃s ∀(K,D) to a
leading universal set-of-reals block, as in J37 5c. So σ^{(ω+1)} is **Π²₁**.

### 4.2 The ZFC upper bound (proved)

**Theorem 4.2.** ZFC ⊢ (σ^{(ω+1)} ∧ c ≥ ℵ_{ω+1}) → c = ℵ_{ω+1}. The
conjunction is Π²₁ ("c ≥ ℵ_{ω+1}" is the Π²₁ negation of the Σ²₁ census of
#121 §5, J37 5e).

*Proof.* Assume c ≥ ℵ_{ω+1}. Then a genuine valid U exists (label
L_{c+ω}), and alignment makes its labels the true ℵ_n and ℵ_{ω+1}. Fix x,
and take the certificate s that Lemma 23 provides against every challenge.
Its block α is named by a label, so it is independent of (K,D).

*Pinning.* Let N* = {t ∈ N : S_t is nonstationary}, computed in V. If
t ∈ Z′ ∩ N_α, then the decoded C_t (the true transcript is among the
challenges K) is a club missing S_t, so t ∈ N*. If t ∈ N_α ∖ Z′ were in
N*, then a challenge D with D_n a club missing S_t would falsify Meets_ω.
So Z′ ∩ N_α = N* ∩ N_α for **every** valid certificate at block α, and
every such certificate reads the same trees T_{α,k}.

*Injection.* Send x to its least certifiable block α_x. If x ≠ x′ had the
same block, their x∗y patterns would differ on some bit (#113 §5, CH-PRICE
§5k). Then one tree T_{α,k} would get both a specialising map into ω and a
branch meeting every level below ω₁ (Payload_ω asks for exactly this). A
specialising map is injective on chains, and the branch is an uncountable
chain, so this is impossible. So x ↦ α_x injects ℝ into I, and
c ≤ ℵ_{ω+1}. ∎

(Confidence: high. This is #113 §5 with the pinning step changed from
"node targets" to "chunk-node targets". Note that pinning only needs the
nodes in N_α, which is why per-block certificates suffice.)

### 4.3 Relative consistency

The [M-design of Lemma M](LEMMA-M-ALEPH-OMEGA-PLUS-ONE.md) supplies
stage 0. Follow it by the stage-1 iteration. In the final model every
valid U reads the same L_I data, including the chunk map of §3.1.
The block payloads decode the true Z ∩ N_α and the kill clubs.
Boundedness and finiteness of intersections of the decoded sets are
absolute, and the unkilled targets meet every ambient club. The
stage-1 certificates therefore pass, and the continuum is I.

**Corollary 4.3.** Con(ZFC) → Con(ZFC + σ^{(ω+1)} + c = ℵ_{ω+1}).
The conjunction σ^{(ω+1)} ∧ c ≥ ℵ_{ω+1} is Π²₁ and implies
c = ℵ_{ω+1} over ZFC by Theorem 4.2.

## 5. Literature (attack 4)

Checked this pass: one search round, plus the two papers read (the first
only partly; see the caveat).

- **Hoffelner, arXiv 2506.12393** (2025), *A Universe with large Continuum,
  global Σ-Uniformization and a projective Well-Order of its Reals*.
  Thm 1.3: over L, for **every regular κ**, a generic extension with
  2^{ℵ₀} = κ, Σ¹_n-uniformization for all n ≥ 2, and a Δ¹₃ well-order of
  the reals. The method is an independent sequence of Suslin trees in L,
  almost-disjoint coding, and a finite-support iteration of length κ. As
  stated, this covers κ = ℵ_{ω+1}, so **Con(c = ℵ_{ω+1} + a Δ¹₃
  well-order)** appears to be in print. The page was read only up to about
  40k of 74k characters. Nothing in the part read discusses singular
  cardinals.
- **Fischer–Friedman–Zdomskyy**, *Projective wellorders and mad families
  with large continuum* (preprint 2010; APAL 2011): c = b = ℵ₃ with a Δ¹₃
  well-order, using stationary kills on ω₂ ∩ cof(ω₁). This is the same
  device as #113 one level down. They expect Jensen coding to give
  "essentially arbitrary values for c". They credit Harrington (Ann. Math.
  Logic 12, 1977) with c ≥ ω₃. Harrington's paper itself was not read.
- **Shelah–Stanley** (JSL 60, 1995): class coding of the universe by a real
  using scales at singulars. Relevant only to decoder (b) in §1.3. Not read.
- **Friedman–Holy**: not located in this pass.

**Does a definable well-order already give a Π²₁ route?** No, not by
itself. "Every proper initial segment of ≺ has size ≤ ℵ_ω" has the form
∀x ∃(census), which is Σ²₁, not Π²₁. And the internal properties of a
particular model do not make ZFC prove c ≤ κ from a Π²₁ sentence. That is
exactly what the marker-pinning step supplies. So, as for finite ℵ_n (J36
item L), the novelty claim is the **Π²₁ pricing**, not the forcing. The
forcing side at ℵ_{ω+1} is partly in print (Hoffelner's stage 1, with no
stage-0 markers). No Π²₁ (or Δ²₁-style) certificate for c = ℵ_{ω+1} was
found.

## 6. Status and next step

| Item | Status |
|---|---|
| Prop 1.1 (positive witnesses are needed) | paper, sketch, high confidence |
| §1.3 (the premise of §6(c) settled: true for decoder (a), false for (b)) | paper |
| Prop 2.1 (host capacity μ), Prop 2.2 (no ℵ₁-windows in L) | paper, proved |
| Lemma 3.2 (chunk lemma, mutual genericity and Suslin preservation) | AI-refereed twice. The countably closed quotient argument is in §3.2. |
| σ^{(ω+1)} is Π²₁ and Theorem 4.2 gives the ZFC upper bound | AI-refereed twice. J38 FIX A confirmed and the local chunk map is defined in §3.1. |
| Lemma M and stage 1 at length ℵ_{ω+1} | AI-refereed twice. See the Lemma M note for the preservation and iteration arguments. |
| Corollary 4.3 | AI-refereed twice. Both proof fixes from the second review are applied. |

See the [second referee report](reviews/reports/ALEPH-OMEGA-PLUS-ONE-SECOND-REFEREE.md) for the review scope and findings.
