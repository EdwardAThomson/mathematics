# Lemma M: stage 0 for the ℵ_{ω+1} route

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](./README.md).

Date: 2026-12-03. Thread "Prove Lemma M for the ℵ_{ω+1} route".
Checklist (frozen, 3 passes): LEMMA-M-ALEPH-OMEGA-PLUS-ONE-CHECKLIST.md.
Master status: line 1 of CH-MASTER-STATUS.md, §7 item
"Write Lemma M". Route note: [ALEPH-OMEGA-PLUS-ONE-ROUTE.md](ALEPH-OMEGA-PLUS-ONE-ROUTE.md)
(PR #144), §3.3, where Lemma M is stated.

Inputs: the route note §§3–4; #117
[reviews/FINITE-ALEPH-QUOTIENT-INDUCTION-NOTES.md](reviews/FINITE-ALEPH-QUOTIENT-INDUCTION-NOTES.md)
§§2–7; #121
[reviews/ALEPH-OMEGA-SUCCESSOR-BUNDLED-CODING-NOTES.md](reviews/ALEPH-OMEGA-SUCCESSOR-BUNDLED-CODING-NOTES.md)
§§2–5; the J36 and J37 reports.

Notation as in the route note: θ_i = ω_i (i ≥ 1), μ = ℵ_ω, I = ℵ_{ω+1},
all computed in L. N_n = ∏_{i<n} ω_{i+1} (n ≥ 1), so |N_n| = θ_n, and
N = ⋃_n N_n. A node t ∈ N_n is "at level n"; its host is θ_{n+1} and its
target S_t ⊆ θ_{n+1} ∩ cof(θ_n) comes from the L-least family of θ_{n+2}
stationary sets with pairwise bounded intersections (route note §3.1).
This is a paper proof. See §6 for the review record.

> **Update 2026-12-05 (J38 fixes applied).** This note and the route note
> were AI-refereed once in J38
> ([reviews/reports/J38-aleph-omega-plus-one-route.md](reviews/reports/J38-aleph-omega-plus-one-route.md)):
> 0 FAILS, 2 FIXes. FIX B (the I⁺-cc count in §3.5 must use fully ground
> conditions) is applied below; FIX A is in the route note §4.1. Two
> typo-level notes are applied too (§3.3: start the chain with the given
> condition and name in M_0; §3.4: the factor θ_{j−1}^{θ_{j−2}} is 1 at
> j = 2). "Refereed" here means checked by an AI model, not by a human
> mathematician.

## 0. Result in one paragraph

**Lemma M holds** for a reorganised stage 0, the *M-design* of §1, and
the M-design is all that the certificate of route note §4 needs (§4
below). The proof turns on one observation. Stage 0 has the form R ⋉ 𝐏:
R = Add(ω₁, N) gives Z, and 𝐏 is a **ground** product in L of
posets P_t = (kill S_t, then code the kill club down to ω₁), where
coordinate t counts only if t ∈ Z. The identity map from the ordinary
product R × 𝐏 onto R ⋉ 𝐏 is a projection (Lemma 2.1). Below a condition
that puts t₀ outside Z, the same holds with t₀ deleted (Lemma 2.2). So
every preservation fact (cardinals, cofinalities, the stationarity of the
unkilled targets, Suslin trees) can be proved for a plain product of
ground posets and then pulled down. In that product R is harmless: it is
countably closed and ℵ₂-cc over L[G_𝐏], since CH holds there. And 𝐏 lives
in L, where GCH holds. So the 2^{ω₁} = I problem, which forced #117 to
work with R_α-names, never arises. At each finite cut θ_j the ground
product splits into three parts. The **upper** part (kills at hosts above
θ_j, coding layers at bases ≥ θ_j) is < θ_j-closed. The **kill host**
part (kills at host θ_j) is θ_j-distributive by the usual safe-model
master condition. The **lower** part is θ_j-Knaster in the actual
quotient, by equal-stem amalgamation (#121 §3, #117 §4). Then König keeps
I, and a size-I dense set gives the I⁺-cc. With route note Theorem 4.2
this gives Corollary 4.3: **a Π²₁ route to c = ℵ_{ω+1} at ZFC strength,
on paper**, with stage 1 still the #112 / #117 §8a template at length I.
See J38 and the [second referee report](reviews/reports/ALEPH-OMEGA-PLUS-ONE-SECOND-REFEREE.md) for the review record.

## 1. The M-design

### 1.1 Why the design changes

Route note §3.3 wrote stage 0 as R ∗ K ∗ H, with K_t an R-name and H the
#121 bundle coding A = (Z, ⟨club_t⟩) ⊆ μ. Two features make that form
hard to analyse. First, H codes Z, which is R-generic, so H's stems are
R-names, and R has size I. Counting R-names for stems gives I, not
something below θ_j. That breaks the #117 §4 signature count. Second, the
kill fields are R-names, so even the kills cannot be counted in L.

Route note §4 does not need either feature. Its certificate only needs,
for each block α:
(a) Z with Lemma 3.2 (chunk trees mutually generic);
(b) S_t nonstationary for t ∈ Z and stationary for t ∉ Z;
(c) for t ∈ Z ∩ N_α, a club C_t ⊆ θ_{n+1} disjoint from S_t, decodable
   from one real together with Z ∩ N_α.
Z ∩ N_α has size ℵ₁ (route note §3.1: ω·ω₁ chunks, each countable), so it
can go straight into the block's real in stage 1. Only the clubs need the
cascade. Coding each club separately makes the coding forcing independent
of Z.

### 1.2 The posets P_t (in L)

Fix in L, for each 1 ≤ i < ω, the L-least family ⟨B^{(i)}_η : η < θ_{i+1}⟩
of unbounded subsets of θ_i with pairwise bounded intersections (#121 §2).
For t at level n let P_t be the finite iteration, computed in L,

```
P_t = Kill(S_t) ∗ Ḣ_{t,n} ∗ Ḣ_{t,n−1} ∗ … ∗ Ḣ_{t,1}.
```

- **Kill(S_t)**: closed bounded subsets c of θ_{n+1} with c ∩ S_t = ∅,
  ordered by end-extension. The conditions are ground (L) sets. It is
  < θ_n-closed: the supremum of a shorter chain has cofinality < θ_n, so it
  is not in S_t ⊆ cof(θ_n). The generic union C_t is a club disjoint from
  S_t. (Closure is automatic for end-extension, and unboundedness is a
  ground density argument, so this holds over any outer model in which the
  filter is generic over L.)
- **Ḣ_{t,i}** (base θ_i): the #117 / #121 persistent-side almost-disjoint
  step. A condition is (s, S): a stem s ⊆ θ_i and a side set S ⊆ X_{t,i+1}
  of protected indices, both of size < θ_i. Here X_{t,n+1} = C_t, and
  X_{t,i+1} is the generic union of the stems at base θ_{i+1}. Extension
  end-extends s, enlarges S, and new stem points avoid B^{(i)}_η for every
  η in the old S. It is < θ_i-closed over its prefix. The density argument
  of #121 §2 gives
  `η ∈ X_{t,i+1} ⇔ X_{t,i} ∩ B^{(i)}_η is bounded in θ_i`. The bottom set
  is Y_t := X_{t,1} ⊆ ω₁.

P_t uses only ground parameters (S_t, the B-families). It does not mention Z.

### 1.3 The ground product 𝐏

𝐏 is the set of ⟨p_t : t ∈ N⟩ ∈ L with p_t ∈ P_t, ordered coordinatewise.
The supports are:

- kill fields: **full** (any subset of N; at level n there are only θ_n
  coordinates, so this is "support ≤ θ_n per level" as in route note §3.3);
- base-θ_i fields: support of size < θ_i (countable at i = 1).

So 𝐏 is the mixed-support product of the iterations P_t. It is countably
closed (coordinatewise lower bounds, countable unions of supports).

### 1.4 Stage 0: S = R ⋉ 𝐏

R = Add(ω₁, N), countable partial functions q : N → 2, ordered by
extension. **S** has underlying set R × 𝐏 and

```
(q′, p′) ≤ (q, p)  :⇔  q′ ⊇ q  and  ∀t ∈ N ( q′(t) = 0  or  p′_t ≤ p_t ).
```

So a coordinate stops counting once q says t ∉ Z. While t is undecided its
field must still be respected. This is a preorder (script check, §2.4).
Write Z = ⋃{q : (q,p) ∈ G}.

**Lemma 1.1.** Let G be S-generic over L.
(i) Z is R-generic over L.
(ii) For t ∈ Z, the set G_t generated by {p_t : (q,p) ∈ G, q(t) = 1} is a
     P_t-generic filter over L.
(iii) So for t ∈ Z, L[G] has a club C_t ⊆ θ_{n+1} disjoint from S_t, and
     Y_t ⊆ ω₁ with C_t decoded from Y_t by the n-step recurrence of §1.2.

*Proof.* (i) (q,p) ↦ q is a projection S → R: if q′ ⊇ q then (q′,p) ≤ (q,p).
(ii) Every condition has an extension that decides t, and for t ∈ Z the
deciding condition in G has q(t) = 1. Two such conditions have a common
extension in G with q(t) = 1, and it is below both at coordinate t, so G_t
is a filter. If D ⊆ P_t is dense and in L, and (q,p) has q(t) = 1, then
replacing p_t by some d ≤ p_t in D gives an S-extension (one coordinate
changes; the supports stay legal). So G_t meets D. (iii) is §1.2 applied in
L[G_t] ⊆ L[G]. The recurrence is absolute: boundedness of a fixed set of
ordinals does not change between models. ∎

Coordinates t ∉ Z carry no information: below any q with q(t) = 0,
changing p_t gives an equivalent condition. So L[G] = L[Z, ⟨G_t : t ∈ Z⟩].

**Lemma M (M-design form).** S is countably closed. It preserves all
cardinals and cofinalities. In L[G], S_t is nonstationary for t ∈ Z and
stationary for t ∉ Z. Every finite product of distinct trees T_{α,k}
(read from Z as in route note §3.1) is Suslin. Stage 1 then packs, for
each block α, the set Z ∩ N_α and the sets ⟨Y_t : t ∈ Z ∩ N_α⟩ into one
subset of ω₁ (§4.2).

Countable closure is immediate (countable sequences of conditions are
handled coordinatewise, and q's union stays countable). Nonstationarity
for t ∈ Z is Lemma 1.1(iii). The rest is §§2–3.

## 2. Pass 1: reduction to a ground product

### 2.1 The two projections

**Lemma 2.1.** The identity map π : R × 𝐏 → S (product order on the left)
is a projection.

*Proof.* The product order implies the S order, so π is order-preserving,
and π(1) = 1. Let (q′,p′) ≤_S (q,p). Define p″ by p″_t = p′_t when
q′(t) ≠ 0 and p″_t = p_t when q′(t) = 0. Then p″_t ≤ p_t for all t, so
(q′,p″) ≤ (q,p) in the product. Also π(q′,p″) ≤_S (q′,p′): at t with
q′(t) = 0 nothing is required, and elsewhere p″_t = p′_t. The set
q′⁻¹(0) is countable, so p″ adds at most countably many coordinates to
each support of p′, and p″ ∈ 𝐏 ∩ L. ∎

**Lemma 2.2.** Fix t₀ ∈ N and q₀ ∈ R with q₀(t₀) = 0. Let 𝐏^{(t₀)} be 𝐏
with coordinate t₀ deleted. The map σ(q,p) = (q, p ∪ {t₀ ↦ 1}) from
(R↾q₀) × 𝐏^{(t₀)} to S↾(q₀, 1) is a projection.

*Proof.* Order-preserving, and σ(q₀,1) = (q₀,1). If (q′,p′) ≤_S σ(q,p),
then q′(t₀) = 0. Define p″ on N ∖ {t₀} as in 2.1. Then (q′,p″) ≤ (q,p) in
the product, and σ(q′,p″) ≤_S (q′,p′): coordinate t₀ is free because
q′(t₀) = 0. ∎

### 2.2 What the projections give

By the projection lemma, each S-generic G is of the form (upward closure
of π[H]) for some R × 𝐏-generic H, and L[G] ⊆ L[H]. If t₀ ∉ Z, then G
contains some (q₀,1) with q₀(t₀) = 0, and likewise L[G] ⊆ L[H′] for an
(R↾q₀) × 𝐏^{(t₀)}-generic H′. Four facts transfer down from such outer
models with the same ordinals:

1. A cardinal of L that is still a cardinal in L[H] is a cardinal in L[G].
2. cf^{L[G]}(α) is squeezed between cf^{L[H]}(α) and cf^{L}(α). So if H
   preserves cofinalities, so does G.
3. A set stationary in L[H′] is stationary in L[G], because a club of L[G]
   is a club of L[H′].
4. An uncountable antichain of a tree in L[G] is one in L[H]. So a tree
   that is Suslin in L[H] is Suslin in L[G].

Since H = Z × G_𝐏 is a product generic, force 𝐏 first. **R is harmless
over L[G_𝐏]**: 𝐏 is countably closed, so L[G_𝐏] has the same reals as L
and satisfies CH. There R is still Add(ω₁, N) with the same conditions. It
is countably closed and ℵ₂-Knaster (Δ-system on countable supports, ω₁^ω =
ω₁ < ω₂). So R preserves all cardinals and cofinalities. It also preserves
stationarity of subsets of every regular λ ≥ ω₂, because in a λ-cc
extension every club contains a ground club. Every target S_t lives in a
host θ_{n+1} ≥ ω₂. So:

**Corollary 2.3.** Lemma M follows from:

**Lemma M′ (in L).** 𝐏 preserves all cardinals and cofinalities. For each
t₀ ∈ N, 𝐏^{(t₀)} keeps S_{t₀} stationary.

(Lemma M′ for 𝐏^{(t₀)} also gives cardinal preservation for it, but only
stationarity is needed from it.)

### 2.3 Suslin trees (done here)

**Lemma 2.4.** In L[H] = L[G_𝐏][Z], every finite product of distinct
T_{α,k} is Suslin. Hence (fact 4) the same holds in L[G].

*Proof.* Z is R-generic over L[G_𝐏] (product lemma). Route note Lemma 3.2
holds with L[G_𝐏] in place of L. Its proof uses only the poset R, the
chunk map e ∈ L, and the dense isomorphism between Add(ω₁,1) and Jech's
forcing under CH. L[G_𝐏] satisfies CH and has the same countable sets as
L, so it has the same Add(ω₁,1) and the same Jech forcing, and the L-least
isomorphism is still a dense isomorphism. So the X_{α,k} are mutually
Add(ω₁,1)-generic over L[G_𝐏], and the decoded trees are mutually
Jech-generic. Each finite tree product is Suslin in the intermediate
extension by its tuple. Apply the countably closed quotient argument
in route Lemma 3.2 over L[G_𝐏] to preserve this product in
L[G_𝐏][Z]. The argument uses the same saturated conditions and the
same chunk map from route §3.1, now with L[G_𝐏] as its ground model. ∎

This replaces the route note's plan ("R-quotient countably closed + Lemma
3.2, with K and H as names") with a shorter argument. 𝐏 is forced
*before* R, so the trees are generic over a model that already contains
all the kills and codes.

### 2.4 Script check

[lemma-m/projection_check.py](lemma-m/projection_check.py) checks the
combinatorics of §1.4 and Lemmas 2.1 and 2.2 by brute force on finite toy
instances (2 nodes with a 4-element P_t; 3 nodes with a 2-element P_t). It
checks that ≤_S is a preorder, that (q,p) ↦ q, π and every σ are
projections. 0 failures. A mutant that also frees *undecided* coordinates
fails thousands of cases, so the check has teeth. Supports, closure and
genericity are infinite matters, argued above.

## 3. Pass 2: Lemma M′

Work in L, with GCH.

### 3.1 The split at a cut

Fix j ≥ 2. For t at level n, split P_t as Up_t ∗ Low_t:

| node level n | Up_t | Low_t |
|---|---|---|
| n ≥ j | Kill(S_t) ∗ Ḣ_{t,n} ∗ … ∗ Ḣ_{t,j} | Ḣ_{t,j−1} ∗ … ∗ Ḣ_{t,1} |
| n = j − 1 | Kill(S_t) (host θ_j) | Ḣ_{t,j−1} ∗ … ∗ Ḣ_{t,1} |
| n < j − 1 | trivial | all of P_t (kill at host ≤ θ_{j−1}, then its layers) |

Let U_j be the product over levels n ≥ j of Up_t, with the supports of 𝐏.
Let M_j = ∏_{t ∈ N_{j−1}} Kill(S_t), with full support. Both are ground
posets, and U_j × M_j is the restriction of 𝐏 to the Up fields. The map
𝐏 → U_j × M_j, p ↦ ⟨p_t↾Up⟩, is onto with exact lifting: strengthen the
Up fields and keep the old Low names. Write Q_j for the actual quotient
over a generic G_U × G_M. It consists of the ground p ∈ 𝐏 whose Up
restriction is in G_U × G_M, with the order of 𝐏. As in #117 §1, a common
extension in Q_j must have its Up restriction in the generic.

**θ_j is regular in L[G_𝐏]** follows from 3.2–3.4: θ_j stays regular
through G_U, then through G_M, and Q_j is θ_j-cc over L[G_U × G_M].

### 3.2 The upper part is < θ_j-closed

Kill(S_t) at level n ≥ j is < θ_n-closed, hence < θ_j-closed. Ḣ_{t,i} with
i ≥ j is < θ_i-closed over its prefix. A finite iteration of such posets
is < θ_j-closed (lower bounds of names by the maximum principle). In the
product, a chain of length λ < θ_j has coordinatewise lower bounds. Kill
supports are full. A union of λ base-θ_i supports, each < θ_i, has size
< θ_i, since θ_i ≥ θ_j > λ is regular.

So W := L[G_U] has no new sequences of length < θ_j. θ_j is regular in W,
W agrees with L on all of GCH below θ_j, and θ_{j−1}^{<θ_{j−1}} = θ_{j−1}
there. Every stationary subset of θ_j in L stays stationary in W. (Use the
standard proof: a < θ_j-closed poset preserves stationary subsets of θ_j.
Build a chain of length < θ_j deciding points of the club name, and take
its lower bound at a limit stage in the stationary set.)

### 3.3 The kill host θ_j: safe models

Write κ = θ_{j−1}, so θ_j = κ⁺. M_j has the same conditions in W as in L.
A condition is a function on N_{j−1} (size κ) into closed bounded subsets
of θ_j, so it is coded by a sequence of length < θ_j, and W adds none.

**Lemma 3.3.** In W, let F ⊆ N_{j−1}, and let M_F = ∏_{t∈F} Kill(S_t),
with full support. Then M_F adds no new sequences of length ≤ κ, so it
keeps θ_j regular. If T ⊆ θ_j ∩ cof(κ) is stationary and T ∩ S_t is
bounded for each t ∈ F, then T stays stationary.

*Proof.* (#117 §5 and its Proposition A source, in the simple case
without low fields.) κ^{<κ} = κ in W. Build a continuous ∈-chain
⟨M_ξ : ξ < θ_j⟩ of elementary submodels of some H(χ)^W of size κ, with
κ ⊆ M_ξ, containing the relevant names and parameters (in particular, put the
given condition and the given club name in M_0, so that the construction
runs below that condition), and with M_{ξ+1}
closed under < κ-sequences. At ξ of cofinality κ, M_ξ is closed under
< κ-sequences: such a sequence lies in some earlier M_η and so in M_{η+1}.
The ordinals δ_ξ = M_ξ ∩ θ_j (ξ ∈ cof(κ)) form a club in θ_j restricted to
cof(κ). Each δ_ξ is an ordinal, because κ ⊆ M_ξ.

The set ⋃_{t∈F} S_t ∩ T is a union of at most κ bounded subsets of θ_j,
so it is bounded. Pick δ = δ_ξ in T above that bound. For the
distributivity claim alone, take any member of the target family outside
F as T. Let M = M_ξ. Enumerate the κ dense open subsets of M_F that lie in
M, and build a descending ⟨p_η : η < κ⟩ in M, with p_{η+1} in the η-th
dense set. Every proper initial segment is in M, by closure under
< κ-sequences. At limits η < κ, take coordinatewise unions plus the
supremum. That supremum has cofinality cf(η) < κ, so it avoids every S_t.
Elementarity puts a lower bound in M.

At stage κ, let p* be the coordinatewise union with δ added at every
t ∈ F. Each coordinate's union is unbounded in δ (density, and t ∈ M
because N_{j−1} ⊆ M), so p*_t is closed. And δ ∉ S_t for t ∈ F. So p* is a
condition below every p_η, and it is (M, M_F)-generic. It decides every
name in M for a function κ → Ord, since κ ⊆ M and each value is decided by
some p_η. This gives the distributivity claim. If Ċ ∈ M names a club,
then Ċ ∩ δ is forced unbounded in δ, so p* ⊩ δ ∈ Ċ ∩ T. ∎

Apply it with F = N_{j−1} for 𝐏, and with F = N_{j−1} ∖ {t₀} and T = S_{t₀}
for 𝐏^{(t₀)} when t₀ is at level j − 1. So W₁ := L[G_U × G_M] still has
**no new sequences of length < θ_j over L**, and θ_j is regular there.

### 3.4 The lower part: θ_j-Knaster in the actual quotient

**Normal forms (in L).** Call p ∈ 𝐏 *normal at j* if every Low field of
every coordinate is a ground object, valid in a way that its own condition
already decides:

- for t at level ≥ j − 1, the base-θ_{j−1} field is a ground pair (s, S)
  with p_t↾Up ⊩ S ⊆ X_{t,j}. (At level j − 1, X_{t,j} = C_t, and this
  holds iff S ⊆ the kill field of p_t.)
- each lower base-θ_i field (i < j − 1) is a ground pair (s_i, S_i) with
  S_i ⊆ s_{i+1}, the stem one layer up (this is what forces S_i ⊆ X_{t,i+1});
  for t at level n < j − 1 the top pair has S_n ⊆ the kill field c_t;
- a coordinate that is nontrivial at base θ_i is nontrivial at all larger
  bases of the same node.

Normal conditions are dense in 𝐏. Treat each coordinate separately.
Within a node, work from the bottom Low field up, as in #121 §2. The
base-θ_i field is a name for a pair of size < θ_i. Its prefix (Up_t and
the Low fields of t at larger bases) is < θ_i-closed: the kill of a node at
level n is < θ_n-closed with n ≥ i, and the larger layers are
< θ_{i+1}-closed. So a chain of fewer than θ_i strengthenings of the
prefix decides the field. Later strengthenings of the prefix keep earlier
decided fields valid. Finally put S_i into the stem one layer up. The
condition forces each η ∈ S_i into X_{t,i+1}. If η lies above the decided
stem s_{i+1}, then η is in no B^{(i+1)}_ζ with ζ in the decided side set,
since otherwise the condition would force η ∉ X_{t,i+1}. So s_{i+1} ∪ S_i
is a legal end-extension. A node may join larger supports of its own
fields, and each layer gains fewer than θ_i new nodes. Choice in L does
this at all coordinates at once.

**Pointwise density in Q_j** (as #117 §2, last paragraph). For p ∈ Q_j,
the Up restrictions of normal refinements of p are dense below p↾Up. Given
a ≤ p↾Up, the condition (a, p's Low names) is in 𝐏, and it has a normal
refinement whose Up part is below a. The generic meets this dense set. So
every p ∈ Q_j has a normal refinement in Q_j.

**The signature** of a normal p is the whole lower-kill function
(levels < j − 1) together with the map (t, i) ↦ s_i on its Low support
(i < j).

**Lemma 3.4.** In W₁, Q_j is θ_j-Knaster.

*Proof.* Let ⟨p^ξ : ξ < θ_j⟩ ∈ W₁ be conditions in Q_j. Refine each to a
normal condition in Q_j. The Low supports (sets of pairs (t,i), i < j) have
size < θ_{j−1}. For j = 2 they are countable. W₁ agrees with L on
sequences of length < θ_j, so ν^{<θ_{j−1}} < θ_j for ν < θ_j, and the
Δ-system lemma gives θ_j many with a root ρ. The possible signatures on ρ,
together with the lower-kill function, number at most
θ_{j−1}^{<θ_{j−1}} · θ_{j−1}^{θ_{j−2}} = θ_{j−1} < θ_j. (The lower kills
are a function on ⋃_{n<j−1} N_n, a set of size θ_{j−2}, with values
bounded subsets of hosts ≤ θ_{j−1}. At j = 2 there are no lower kills,
θ_{j−2} is not defined, and the factor is 1.) Thin out to θ_j many with one
signature.

Any two of them, p and z, are compatible in Q_j. Pick a ∈ G_U × G_M below
p↾Up and z↾Up. Define r: Up part a; lower kills the common function; at
each (t,i) in both Low supports, the common stem with the union of the two
side sets; elsewhere the entry of whichever condition has one. Then:

- r ∈ L, and its supports are unions of two legal supports.
- Each union of side sets is valid. At the top Low layer, a forces both
  S ⊆ X_{t,j} (a ≤ p↾Up, z↾Up; at level j − 1, a's kill field end-extends
  both kill fields). Below that, both sides lie in the common stem one
  layer up. At level < j − 1, they lie in the common kill field.
- r ≤ p and r ≤ z. The stems are the same, so no new stem points are
  added and the avoidance clause is vacuous. The side sets only grew.
- r↾Up = a ∈ G_U × G_M, so r ∈ Q_j.

So no θ_j many conditions form an antichain. ∎

This is #117 §4 and #121 §3 in their simplest form. There is no auxiliary
poset to carry through Easton's lemma: W₁ already has GCH below θ_j, and
the stems are ground objects.

Since W₁ ⊨ "θ_j regular" and Q_j is θ_j-cc there, θ_j is regular in
L[G_𝐏]. A θ_j-cc forcing preserves stationary subsets of θ_j. With 3.2 and
3.3, S_{t₀} (t₀ at level j − 1) stays stationary under 𝐏^{(t₀)}. Run the
argument with node t₀ deleted throughout: deleting a coordinate changes
none of the counts.

### 3.5 The other cardinals and all cofinalities

- **ω₁**: 𝐏 is countably closed. It adds no countable sequences of
  ordinals, so CH and ω₁ survive.
- **θ_j, j ≥ 2**: §§3.2–3.4.
- **μ**: the supremum of preserved cardinals.
- **I**: König, as in #121 §4. No countable sequences are added, so
  ([μ]^ω)^{L[G_𝐏]} = ([μ]^ω)^L, which has L-size μ^ω = I. If I had size μ
  in L[G_𝐏], this set would have size μ there, against König, because
  cf μ = ω. So I is a cardinal, and it is μ⁺ of the extension, hence
  regular.
- **Above I**: call p ∈ 𝐏 a *ground condition* if every field, at every
  layer of every node, is a ground pair (a bounded set and a side set in
  L, not a name). Ground conditions are dense: run the bottom-up decision
  of §3.4 on all layers of each node at once (each node has finitely many
  layers, and the prefix of the base-θ_i field is < θ_i-closed). This
  replaces "normal conditions" in the count, since normality in §3.4 is
  relative to a cut j and leaves Up fields as names (J38 FIX B). Ground
  conditions of 𝐏 number at most I in L. Kill fields:
  ∏_n θ_{n+1}^{θ_n} = μ^ω = I. Base-θ_i fields: μ^{<θ_i} ≤ I supports,
  and θ_{i+1}^{<θ_i} = θ_{i+1} values per field, so θ_{i+1} per support.
  Over countably many layers that is I^ω = I. So 𝐏 has a dense set of size
  I, is I⁺-cc, and preserves every cardinal ≥ I⁺ and its regularity.
- **Cofinalities**: every L-regular cardinal stays regular (the list above
  covers ω, ω₁, each θ_j, I, and those ≥ I⁺). A new short cofinal sequence
  in any ordinal would give one in its L-cofinality through a ground
  cofinal map (#117 §6).

This proves Lemma M′, and with Corollary 2.3 and Lemma 2.4, Lemma M for
the M-design. ∎

### 3.6 What replaced what (against the route note's §3.3 table)

| Route note §3.3 row | Here |
|---|---|
| ω₁, no new ω-sequences, I kept | §3.5, with König unchanged |
| ≥ I⁺ "count to be written" | §3.5: normal forms of 𝐏 number μ^ω = I |
| each θ_j: term projection (#117 §3) + signatures (#117 §4) | §3.2 (upper part is a real factor, < θ_j-closed in L; no term forcing, since 𝐏 has no low part) + Lemma 3.4 (signatures counted in W₁, which has GCH below θ_j) |
| kill host θ_j at every cut (#117 §5 safe models) | Lemma 3.3, safe models of size θ_{j−1} in W, with no low amalgamation (there is no low forcing inside 𝐏) |
| trees Suslin | Lemma 2.4: force 𝐏 first, then Lemma 3.2 over L[G_𝐏] |
| GCH-dependent counts in H | all counts in L or W₁; Z never enters 𝐏 |
| "the kill at θ_j interacting with kills above and below" (the new difficulty) | above: absorbed into the < θ_j-closed U_j; below: lower kills have only θ_{j−1} possible values in total and sit in the signature |

The interaction the route note flagged as new turns out to be mild once R
is factored out. Kills above θ_j are < θ_j-closed. The kill at θ_j is a
product of κ kills at one host, which one safe model handles. Kills below
θ_j form a poset of size θ_{j−1}.

## 4. Pass 3: the certificate and stage 1 with the M-design

### 4.1 Changes to σ^{(ω+1)} (route note §4.1)

Only the decoding inside the certificate changes. The quantifier shape
and Theorem 4.2's proof do not.

- **s** codes a block label α, a partner y, and one real R_x. Through the
  ground a.d. family ⟨a_ξ⟩, R_x decodes a subset of ω₁. A fixed ground
  pairing (L-definable from e(α,·), route note §3.1) reads off the switch
  witnesses for the T_{α,k}, a set Z′_α ⊆ N_α, and sets Y′_t ⊆ ω₁ for
  t ∈ Z′_α. The separate marker real r₀ is no longer needed.
- **Transcript(U,s,K)**: K is a universal set of reals coding the tagged
  graph of all X′_{t,i} (t ∈ Z′_α, 1 ≤ i ≤ n_t + 1), with X′_{t,1} = Y′_t.
  It checks, with number and real quantifiers over labels,
  X′_{t,i+1} = {η < θ_{i+1} : X′_{t,i} ∩ B^{(i)}_η bounded in θ_i}, and sets
  C′_t = X′_{t,n_t+1}. The depth n_t varies with t. That is exactly the
  situation #121 §5 handles with a universal transcript, and the true
  transcript is unique, so the J37 5c uniqueness argument applies
  unchanged.
- **Payload_ω** and **Meets_ω**: as in the route note, with Z′ ∩ N_α read
  as Z′_α.

The pinning step of Theorem 4.2 uses only: marked ⇒ decoded club missing
the target; unmarked ⇒ every challenge club meets the target. Both are
unchanged, so Theorem 4.2 stands as proved. Lemma 23 still moves ∃s ∀(K,D)
to the front, so σ^{(ω+1)} is still Π²₁.

### 4.2 Stage 1 inputs

Stage 1 is the #112 finite-support ccc iteration of length I (route note
§3.4, #117 §8a). It needs:

- I regular and I^ω = I: §3.5. No ω-sequences are added, and I^ω = I in L.
- Iterand labels come from a stage-0 set of size ℵ₁, as in #112.
  The marker data Z ∩ N_α and ⟨Y_t : t ∈ Z ∩ N_α⟩ belong to L[G].
  The switch witnesses become available during the block's stage-1
  substeps. In the extension just before the code substep, pack both
  kinds of data into one subset of ω₁ by the ground pairing and code it
  by a real with the σ-centered almost-disjoint forcing of #112 §5.
- Hosts θ_{n+1} ≥ ω₂ regular: Lemma M.
- Unused finite products of the T_{α,k} Suslin: Lemma 2.4.
- The marker pattern: ccc forcing keeps stationary sets stationary, and
  kills stay kills.

In the final model the true transcript decodes the true C_t, because the
recurrence of §1.2 is absolute. The unkilled targets meet every club. So
the model satisfies σ^{(ω+1)} and c = I.

### 4.3 The route

**Corollary 4.3 (route note).** Con(ZFC) → Con(ZFC +
σ^{(ω+1)} + c = ℵ_{ω+1}), and σ^{(ω+1)} ∧ c ≥ ℵ_{ω+1} is Π²₁. So
c = ℵ_{ω+1} has a Π²₁ route at ZFC strength, the same price as each finite
ℵ_n.

J38 and the [second referee report](reviews/reports/ALEPH-OMEGA-PLUS-ONE-SECOND-REFEREE.md) checked the
#112 / #117 §8a template at the singular-successor length I.

### 4.4 Remark on #117 (not used)

The projection trick of §2 does not depend on ℵ_{ω+1}. In #117 the kill
activity also depends on the low generic (tree nodes), and #117 codes
clubs whose activity is R_α-dependent. The same move should apply there:
make the kill and coding posets ground, switch them on by the low generic,
and project from the product. It looks as if it would shorten #117 §§2–5.
This is not checked, and nothing here depends on it.

## 5. Weak points for a referee

1. **§1.1, the design change.** The claim is that route note §4 needs only
   (a)–(c). The referee should check §4.1 against route note §4.1 and J37
   5c (the universal transcript with variable depth).
2. **Lemma 2.1, the definition of ≤_S.** Undecided coordinates must be
   respected. Otherwise the identity is not a projection; the script's
   mutant shows this. The proof is short, but everything rests on it.
3. **Lemma 3.3.** This is the standard safe-model master condition. It is
   written out for a full-support product of κ kills at one host, with
   κ^{<κ} = κ in W. The point to check is that W (after the upper part)
   still has κ^{<κ} = κ and the same M_j. §3.2 argues both from
   < θ_j-closure.
4. **Normal forms (§3.4).** The density of normal forms and the pointwise
   density in Q_j follow #117 §2 and #121 §2. Check that deciding a Low
   field never needs closure beyond what its own node's prefix has.
5. **Stage 1** is a template (§4.3).

Confidence: high for §2, Lemma 2.4 and §3.5; medium-high for Lemmas 3.3
and 3.4 as written (standard arguments, briefly written); high that §4.1's
changes leave Theorem 4.2 intact.

## 6. Status

| Item | Status |
|---|---|
| M-design (§1); Lemma 1.1 | paper, proved |
| Lemmas 2.1, 2.2 (projections) | paper, proved; script-checked on finite toys |
| Lemma 2.4 (Suslin preservation) | AI-refereed twice. The quotient argument is supplied in route Lemma 3.2 and applied in §2.3. |
| Lemma M′ (closure, safe models, Knaster quotient and cardinal preservation) | AI-refereed twice. J38 FIX B confirmed. |
| Lemma M (M-design) and Corollary 4.3 | AI-refereed twice. The two proof fixes from the second review are applied. |
