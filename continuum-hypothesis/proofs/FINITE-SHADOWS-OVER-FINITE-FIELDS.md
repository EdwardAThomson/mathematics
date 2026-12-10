# Finite shadows of CH over finite fields and over F_q(t)

> **Release note (2026-12-09).** Nothing in this note has been checked by a human referee, or by an independent AI reviewer. It has had one self-check pass by the AI session that wrote it. One upper bound (Theorem C) rests on an October 2026 preprint. See [the proofs README](README.md).

Written 2026-12-09. Follow-up to [FINITE-SHADOWS-OF-CH.md](FINITE-SHADOWS-OF-CH.md)
("the first note" below), which worked over ℝ. The question is whether the
polynomial setting, F_q and F_q[t] (equivalently its fraction field F_q(t)),
says anything new about the finite shadows of CH.
Code and data: `ch-shadows/fq/`, `ch-shadows/data/`.

Tags: **[classical]** published (source named), **[checked]** statement read
in the source on 2026-12-09, **[proved]** argued in full here, **[script]**
computed by the named script, **[expected]** believed but not checked,
**[open]**. Nothing here has been refereed, by AI or by humans.

## 0. In plain language

Recall the set-up from the first note. A *cloud* around a point c is a set that
meets every line through c in finitely many points. Komjáth and Schmerl
proved that the plane ℝ² is a union of m clouds (centres not all on a line)
exactly when 2^ℵ₀ ≤ ℵ_{m−2}. So three clouds is CH, four clouds is
2^ℵ₀ ≤ ℵ₂, and so on. The *finite shadow* asks: for n points, how many
points must some line through some centre carry, at best? Call that the
*load*. Over ℝ, the first note found:

- two or three clouds: load about √n;
- four or more clouds, centres not all on a line: load between n^{1/3} and
  n^{5/11}. So the finite shadow sees exactly one step, from three clouds
  to four, which is the step from CH to 2^ℵ₀ = ℵ₂.

This note reruns that over other fields. The results:

1. **Over a finite field F_q, at full size, the step disappears.** Take all
   q² points of the plane. Every number of clouds then has load about q/m,
   which is √n/m. Exponent 1/2 for every m. This is checked exactly for all
   86 cases with q ≤ 32 and m ≤ 6 (§2). The reason is that a finite field is
   closed under both + and ×, and that is exactly the structure that over ℝ
   only three pencils can exploit.
2. **Over F_p at small sizes, the step comes back.** For n up to p^{5/4},
   four clouds have load at most about n^{7/15}, below √n. This uses the
   Stevens–de Zeeuw incidence bound (§3). In between there is a transition
   that we bound but do not pin down.
3. **Over F_q(t), the field of fractions of polynomials, the step is there
   at every size**, with a constant that depends on q. Four clouds have load
   between n^{1/3} and n^{17/35}. The lower bound is a polynomial version of
   the known integer construction. The upper bound uses an October 2026
   incidence theorem for F_q(t) (Tartarotti), which is new and not yet
   refereed. An earlier, weaker bound (Bays–Martin, arXiv 2104.04339) already gives
   an exponent strictly below 1/2 (§4).
4. **Over the algebraic closure of F_p, the step is gone**: the load
   reaches √n/m at arbitrarily large sizes n, because the field contains
   F_{p^k} for every k (§2, Corollary 2).
5. **What this says about CH (§6).** The infinite cloud theorem depends
   only on the size of the field: for every field K, |K| ≤ ℵ_n exactly when
   K² is a union of n + 2 clouds (Theorem E, proved by
   checking that Komjáth's and Schmerl's proofs are field-free, with an
   algebraic replacement for the one topological step). The
   finite step does not: it is present over ℝ, ℂ and F_q(t), and absent
   over F̄_p and over F_q at full size. So the 3 → 4 step that the first note found is
   a sum–product phenomenon. It measures how far the field is from
   containing a large finite subfield, not the size of the continuum. This
   is a sharper version of the first note §2 ("finite shadows only count"): a
   control experiment in which the infinite statement is held fixed and the
   finite shadow moves.

## 1. Set-up

Centres c₁,…,c_m are points of the projective plane over a field K, so a
centre may be at infinity (a direction). For a finite set F of affine
points that are not centres, a *slot* is a pair (i, line through c_i). The
load of F is the least k such that each point can be given to one of its m
slots with no slot used more than k times.

**Lemma 1 (Hall; the first note, §2) [proved there].** load(F) = ⌈max_T |cov_F(T)| / |T|⌉,
where T ranges over sets of slots and cov_F(T) is the set of points of F
all of whose slots lie in T. The proof is field-free.

**Consequence.** Let h(L) be the largest number of points of K² all of whose
slots lie in some set T of L slots. Then the largest load over n-point sets is

  f_m(n) = max_L ⌈min(n, h(L)) / L⌉.

Over a finite field this is exact (it is how `fp_rich_milp.py` turns exact
h into exact f). In general it says: a bound h(L) ≤ C L^γ on rich points
gives f_m(n) ≤ C' n^{1−1/γ}, and a construction with h(L) ≥ c L^γ gives
f_m(n) ≥ c' n^{1−1/γ} along that family. Over ℝ, γ = 2 for three pencils
(exponent 1/2), and 3/2 ≤ γ ≤ 11/6 for four non-collinear pencils
(exponents 1/3 and 5/11).

**Projective invariance [proved, the first note §7].** PGL(3,K) maps lines through c
to lines through the image of c. Over any field it acts transitively on
ordered frames (four points, no three collinear) and on configurations
"three collinear plus one off the line". So for four centres there are, up
to equivalence, three types in every field: general position, exactly
three collinear, all collinear.

## 2. Finite fields at full size: no step

**Theorem A [proved].** Let K = F_q and let c₁,…,c_m be any m ≥ 2 distinct
points of PG(2,q). Let F be the set of affine points of AG(2,q) that are not
centres, so |F| ≥ q² − m. Then

  (q² − m) / (m(q+1)) ≤ load(F) ≤ ⌈q/m⌉.

In particular load(F) = Θ(√|F|/m) for every m: the exponent is 1/2 for
every number of clouds.

*Proof.* Lower bound: there are at most m(q+1) slots, and Lemma 1 with T =
all slots. Upper bound: give each point weight 1/m on each of its m slots.
A line through a centre has at most q affine points, so every slot carries
at most q/m. This is a fractional solution of the flow problem of Lemma 1
with capacity ⌈q/m⌉ on every slot. Max-flow with integer capacities has an
integral optimum of the same value, so an integral assignment with load
≤ ⌈q/m⌉ exists. ∎

**Exact values [script, `fq/fq_planes.py`, `data/fq_planes.txt`].** For every
q ∈ {2,3,4,5,7,8,9,11,13,16,17,19,23,25,27,29,31,32} and m = 2,…,6 (m ≤ 4 for
q = 2, 3, which have no five points in general position; centres in
general position: the frame [1:0:0], [0:1:0], [0:0:1], [1:1:1], then greedy),
86 cases in all, the exact max-flow load equals ⌈|F| / (number of slots that
meet F)⌉. So the densest set of slots is always "all of them": the whole
plane is perfectly homogeneous. (This corrects nothing in the first note; its §3
already found the counting bound in AG(2,p), with a different choice of F.)

**Corollary 2 (subfields) [proved].** Four centres in general position are
projectively equivalent to the frame, which is defined over the prime field
F_p. So in F_{p^k}, for every j dividing k, the subplane AG(2,p^j) with the
frame centres has n ≈ p^{2j} points and load ≈ p^j/4 = √n/4. Over F̄_p (the
algebraic closure), any finite set of centres lies in some PG(2,p^k), so
for every m and every set of centres f_m(n) ≥ c√n/m along n = p^{2k},
k → ∞. Over F̄_p the four-cloud exponent is 1/2: there is no 3 → 4 step at
all. The subplane rows of `fq_planes.py` confirm that the subplane load is
the load of AG(2,p^j) itself, as it must be (a line through two subplane
points is a subplane line).

**Three clouds in any field [proved].** For three non-collinear centres,
take the frame ∞_x, ∞_y, O and a geometric progression G = {g^i : 0 ≤ i < t}
with g of multiplicative order at least 2t. Then G × G has t² points on
t + t + (2t − 1) slots, load ≥ t²/(4t−1) ≈ √n/4. Such g exists in F_p for
t ≤ (p−1)/2 (F_p^× is cyclic) and in F_q(t) for every t (take g = the
variable). For collinear centres (directions), additive structure does the
same: in F_q(t) the polynomials of degree < d are an additive group, and
A × A with three directions has load |A|/3 = √n/3. So the three-cloud row
is 1/2 in every field and at every scale, exactly as over ℝ.

**Exact maxima over small F_p [script, `fq/fp_rich_milp.py`,
`data/fp_rich_milp.txt`].** With N chosen lines in each pencil (frame
centres; MILP solved to optimality by HiGHS), the largest number of
3-rich and 4-rich points is:

| p | N | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|---|---|
| 5 | 3 pencils | **4** | 7 | **16** | 20 | | |
| 5 | 4 pencils | 3 | 7 | 13 | 20 | | |
| 7 | 3 pencils | **4** | **9** | 13 | 21 | **36** | 42 |
| 7 | 4 pencils | 3 | 7 | 11 | 20 | 31 | 42 |

The bold entries are N² exactly, at N = 2, 4 (p = 5) and N = 2, 3, 6
(p = 7): the divisors of p − 1 above 1, where F_p^× has a subgroup of
order N and the subgroup grid G × G is the group configuration. At every
other N in the table three pencils fall short of N², and four pencils
fall short of N² at every N. These fields are far too small to read exponents from;
the table is there to show the group mechanism directly. The p = 11 and
p = 13 runs were stopped: each MILP hit its 120-second limit.

## 3. Prime fields at smaller sizes: the step returns

Over F_p the incidence theorems of ℝ fail at full size (§2), but hold for
sets that are small compared with p.

**Sources.**
- Stevens, de Zeeuw, *An improved point-line incidence bound over arbitrary
  fields* (arXiv 1609.06284, Bull. LMS 2017), Theorem 4 [checked]: for
  A, B ⊂ F with |A| = a ≤ b = |B|, ab² ≤ n³, and a set of n lines, and, in
  characteristic p, an ≪ p²:
  I(A × B, lines) ≪ a^{3/4} b^{1/2} n^{3/4} + n.
- Vinh, *The Szemerédi–Trotter type theorem and the sum-product estimate in
  finite fields* (Europ. J. Combin. 2011) [classical]: for P points and 𝓛
  lines in F_q², |I(P,𝓛) − |P||𝓛|/q| ≤ q^{1/2} (|P||𝓛|)^{1/2}.
- Roche-Newton, Warren, arXiv 1805.09188 [checked]: their Theorem 1
  (O(n^{11/6}) four-rich points over ℝ) is proved with Szemerédi–Trotter;
  a remark says that over F_p the Stevens–de Zeeuw bound gives O(n^{2−1/8}).
  So the small-scale part of Theorem B below is their remark, made explicit
  with its range.

**Theorem B [proved, from the sources].** Let p be prime and let the centres
include four that are not all collinear. Let h(L) be as in §1. Then

  h(L) ≪ L^{15/8}                              for L ≤ c p^{2/3},
  h(L) ≤ 2L + p^{1/4} L^{3/2} + p^{−1/2} L^{5/2}   for all L.

Consequently, writing n = p^β, the largest load satisfies f(n) ≪ n^{e⁺(β)}
with

  e⁺(β) = 7/15                    for β ≤ 5/4,
  e⁺(β) = (β + 1/2)/(3β)          for 5/4 ≤ β ≤ 11/8   (from 7/15 down to 5/11),
  e⁺(β) = (3β − 1)/(5β)           for 11/8 ≤ β ≤ 2     (from 5/11 up to 1/2).

*Proof.* As in the first note §9, reduce to four centres, in general position or
with exactly three collinear, and by projective invariance (over F_p) to
the frames ∞_x, ∞_y, O, E or ∞_x, ∞_y, ∞_diag, O. Take the general-position
case; the other is the same with the relation ar = a' − d' (the first note §9).

A point (x, y) has slot coordinates a = x, b = y, r = y/x, s = (y−1)/(x−1).
Let T have L slots, so the coordinate sets A, B, R, S have size ≤ L. Points
with x ∈ {0, 1} lie on two vertical lines; there are at most 2L of them.
For the rest, let n_b be the number on the horizontal line y = b. By
Cauchy–Schwarz, (n − 2L)² ≤ |B| Σ_b n_b². Send an ordered pair (P, P') on a
common horizontal line to the point (a_P, s_{P'}) ∈ A × S and the line

  ℓ_{r_P, a_{P'}} : Y (a_{P'} − 1) − r_P X + 1 = 0

in the (X, Y)-plane. The point is on the line, because both b_P − 1 and
s_{P'}(a_{P'} − 1) equal y − 1. The map is injective (r_P and a_P fix P, and
a_{P'} with y fixes P'), and distinct (r, a') give distinct lines (a' ≠ 1).
So Σ_b n_b² ≤ I(A × S, 𝓛) with |A|, |S| ≤ L and |𝓛| ≤ L².

Pad A and S to size L and 𝓛 to L² lines (this only adds incidences). Stevens–
de Zeeuw with a = b = L, n = L²: the condition ab² = L³ ≤ L⁶ holds, and an =
L³ ≪ p² holds for L ≤ c p^{2/3}. So I ≪ L^{3/4} L^{1/2} L^{3/2} + L² = O(L^{11/4}),
and n − 2L ≪ (L · L^{11/4})^{1/2} = L^{15/8}. Vinh with |P| = L², |𝓛| = L²
gives I ≤ L⁴/p + p^{1/2} L², so n − 2L ≤ (L⁵/p + p^{1/2} L³)^{1/2}, which is at
most the second bound.

For the loads, f(n) ≤ max_L min(n, h(L))/L + 1. For n ≤ p^{5/4}: on
L ≤ c p^{2/3} the maximum is at h(L) = n, giving n^{7/15}; for L > c p^{2/3},
n/L ≪ n p^{−2/3} ≤ n^{7/15}. For larger n the crossing h(L) = n falls in the
Vinh range: if the p^{1/4}L^{3/2} term dominates (p^{2/3} ≤ L ≤ p^{3/4}),
L* = (n p^{−1/4})^{2/3} and n/L* = p^{(β+1/2)/3}; if the p^{−1/2}L^{5/2} term
dominates (L ≥ p^{3/4}), L* = (n p^{1/2})^{2/5} and n/L* = p^{(3β−1)/5}. The
pieces meet at β = 5/4 (value 7/15) and β = 11/8 (value 5/11). ∎

**Lower bounds [proved; script].** Writing n = p^β:

- *Integer construction, β ≤ 3/2.* Points (i/j, k/j) mod p with
  1 ≤ i, j, k ≤ M, gcd(i,j) = gcd(k,j) = 1, frame centres. The slope from
  a centre (x₀, y₀) is (k − y₀j)/(i − x₀j), a ratio of integers below 2M, so
  each pencil has O(M²) lines and there are ≍ M³ points. For M² < p the
  reduction mod p is injective on points (i/j ≡ i'/j' forces
  p | ij' − i'j, which is below M² in absolute value) and keeps every
  incidence (the identities have denominators i − x₀j, nonzero mod p). So
  h(L) ≫ L^{3/2} and f(n) ≫ n^{1/3} for n ≤ c p^{3/2}. Checked exactly
  by `fq/fp_integer_construction.py` (`data/fp_integer_construction.txt`):
  M = 10 … 60 at p up to 10⁶ + 3, points distinct, n/N^{3/2} ≈ 0.33,
  exact loads 2, 3, 5, 6, 9.
- *Random sub-pencils, all β ≤ 2.* Choose N lines in each pencil uniformly
  at random. A point off the special lines is rich with probability about
  (N/p)⁴, so some choice has ≳ N⁴/p² rich points on 4N slots. This gives
  f(n) ≫ n^{3/4} p^{−1/2}, exponent (3β − 2)/(4β), which beats 1/3 for
  β > 6/5 and reaches 1/2 at β = 2.

| n = p^β | load exponent over F_p, 4 non-collinear clouds |
|---|---|
| β ≤ 6/5 | between 1/3 and 7/15 |
| 6/5 ≤ β ≤ 5/4 | between (3β−2)/(4β) and 7/15 |
| 5/4 ≤ β ≤ 2 | between (3β−2)/(4β) and e⁺(β) above |
| β = 2 | exactly 1/2 (Theorem A) |

Compared with ℝ (between 1/3 and 5/11): at small scale the F_p upper bound
7/15 ≈ 0.467 is weaker than 5/11 ≈ 0.455 only because the incidence bound is
weaker; the lower bound is the same construction. At β = 11/8 the Vinh bound
gives exactly 5/11 again, which is a coincidence of exponents and not a
real-number phenomenon.

## 4. Polynomials: F_q[t] and F_q(t)

Finite subsets of F_q[t] are finite subsets of K = F_q(t), so we work there.
K has characteristic p, so Stevens–de Zeeuw (which needs sets small
compared with p) says nothing for large sets. Two recent results do.

**Sources.**
- Bays, Martin, *Incidence bounds in positive characteristic via valuations
  and distality*, arXiv 2104.04339 [checked: abstract and main theorems via a
  reading tool]. Theorem 1.1: for K finitely generated over F_p (so
  F_q(t)), and any algebraic relation that is K_{d,s}-free, a power-saving
  Zarankiewicz bound holds for all finite sets, with no size condition.
  For point–line incidences the saving exponent depends on q.
- M. Tartarotti, *Relative distality and incidence bounds in positive
  characteristic*, arXiv 2610.37532 (27 Oct 2026) [checked: Theorem 2 read
  via a reading tool; the abstract read directly on 2026-12-09 and it
  states the same bound]: for finite sets P of points and 𝓛 of lines in
  F_q(t)², I(P, 𝓛) = O_q(|P|^{8/9} |𝓛|^{5/9} + |P| + |𝓛|). The same holds over
  any field with a valuation whose residue field is F_q, for example
  F_q((t)). The bound fails over F̄_p, as it must (Corollary 2). New preprint,
  not refereed.

**Theorem C [proved, conditional on Tartarotti Theorem 2].** Over K = F_q(t)
(or F_q((t))), for centres including four that are not all collinear,

  h(L) = O_q(L^{35/18}) and f(n) = O_q(n^{17/35}),   17/35 ≈ 0.486 < 1/2,

at every scale n. With only arXiv 2104.04339 the same argument gives an
exponent 1/2 − c_q with c_q > 0 depending on q.

*Proof.* The pairing of Theorem B is field-free: Σ_b n_b² ≤ I(A × S, 𝓛) with
|A × S| ≤ L² and |𝓛| ≤ L². Tartarotti gives I = O_q(L^{16/9} L^{10/9} + L²) =
O_q(L^{26/9}). So (n − 2L)² ≤ L · O_q(L^{26/9}), n = O_q(L^{35/18}), and the
load exponent is 1 − 18/35 = 17/35. ∎

The constant must grow with q: the subplane F_q² ⊂ K² has n ≈ q² and load
≈ q/4, so C_q ≥ q^{1/35}/4. That is the finite subfield F_q acting as a
bounded copy of the §2 obstruction.

**Proposition D (lower bound in F_p(t)) [proved; script].** Let
P_d = polynomials over F_p of degree < d and J_d = monic polynomials of
degree < d. The points (i/j, k/j) with j ∈ J_d, i, k ∈ P_d, gcd(i, j) =
gcd(k, j) = 1 are distinct (lowest terms), and there are ≍ p^{3d} of them
(here and below the implied constants depend on p, which is fixed).
From a centre (x₀, y₀) ∈ F_p² the slope is (k − y₀j)/(i − x₀j), a ratio of
two elements of P_d, so each pencil uses at most p^{2d} lines. Hence
h(L) ≫ L^{3/2} and f(n) ≫ n^{1/3}, for the frame and so (projective
invariance) for any four centres in general position, at every scale.
Over F_q(t), F_p(t) is a subfield, so the same holds.

`fq/fqt_construction.py` (`data/fqt_construction.txt`) builds it exactly:

| p | d | points n | lines per pencil N | n / N^{3/2} | exact load |
|---|---|---|---|---|---|
| 2 | 3 | 164 | 33 | 0.87 | 2 |
| 2 | 4 | 1,292 | 129 | 0.88 | 3 |
| 2 | 5 | 10,268 | 513 | 0.88 | 6 |
| 2 | 6 | 82,268 | 2,049 | 0.89 | ≥ 11 (Hall, all slots) |
| 3 | 3 | 4,829 | 244 | 1.27 | 5 |
| 5 | 2 | 2,621 | 126 | 1.85 | 6 (m = 4), 5 (m = 5), 4 (m = 6) |

The ratio n/N^{3/2} is stable in d, as Proposition D predicts.

**So over F_q(t):** four non-collinear clouds have exponent in [1/3, 17/35]
at every scale (the upper end conditional on a new preprint), and three
clouds have exponent 1/2. The polynomial world behaves like ℝ, with the
finite subfield F_q as a bounded defect. This is the usual integers ↔
polynomials analogy, and here it holds.

## 5. The table across fields

| field | size | 3 clouds | 4 non-collinear clouds |
|---|---|---|---|
| ℝ, ℂ | continuum | 1/2 | [1/3, 5/11] (RNW; ℂ by the RNW remark on Tóth/Zahl) |
| F_q(t), F_q((t)), q fixed | countable; continuum | 1/2 | [1/3, 17/35], constant grows with q (Theorem C, Prop. D) |
| F_p, n ≤ p^{6/5} | finite | 1/2 | [1/3, 7/15] (Theorem B) |
| F_p, n ≈ p² | finite | 1/2 | 1/2 (Theorem A) |
| F̄_p, alg. closure of F_p((t)) | countable; continuum | 1/2 | 1/2 along n = p^{2k} (Corollary 2) |

For the algebraic closure of F_p((t)), which contains F̄_p, Corollary 2 applies
to the frame, so four clouds in general position already reach 1/2.

## 6. What this says about CH

**The infinite theorem does not see the field [proved].**

**Theorem E.** Let K be any field and n ≥ 1. Then |K| ≤ ℵ_n if and only if
K² is a union of n + 2 clouds. For the forward direction the centres can be
any n + 2 points of K² in general position. In particular, for every field
K of size continuum: CH ⇔ K² is a union of three clouds, and
2^ℵ₀ ≤ ℵ_n ⇔ K² is a union of n + 2 clouds.

*Sources read in full on 2026-12-09.* Soukup, *Davies-trees in infinite
combinatorics* (arXiv 1407.3604), §5, proof of Theorem 5.2 (1) ⇒ (2),
following Komjáth. Desrochers, *Clouds in higher dimensions* (arXiv
1910.06406), §3, proof of Theorem 3.1, following Schmerl. Schmerl's own
paper (Fund. Math. 177, 2003) was not read; its abstract states the result
for "the plane".

*Proof of ⇒ (Komjáth's direction) [checked: the proof is field-free].* The
proof covers K² by a Davies tree of countable elementary submodels M_α,
each initial segment a union of n submodels N_{α,i}. This needs only
|K²| ≤ ℵ_n. It lists the countably many new lines through the centres in
each M_α and puts into F(l_{α,j}) the intersections of l_{α,j} with the
earlier lines of the list and with the finitely many lines joining two
centres. It uses only three facts: two distinct lines meet in at most one
point; that point is definable from the two lines, so it lies in any
submodel containing both; and the general-position centres give
C(n+2, 2) distinct joining lines. All three hold in the plane over any
field. Observation 5.3 (a point new at stage α lies on at most n of its
n + 2 centre lines from earlier stages) is pigeonhole plus the second fact.

*Proof of ⇐ (Schmerl's direction).* If K is countable (or finite), there
is nothing to prove. Let K be uncountable, and let C₁, …, C_m (m = n + 2) be clouds around
p₁, …, p_m that cover K². Translate so that every p_i ≠ 0. Desrochers'
argument (with N = 2) uses: the linear map T : K^m → K² with T(e_i) = p_i;
the embedding E(x) = [x : 1] of K^m in P^m(K); and a projective linear map
S with S(E(0)) = E(0) and S(E(e_i)) = ∞_i, the point at infinity of the
i-th axis. S exists over any field, because [0:1] and the [e_i : 1] are
linearly independent, and so are [0:1] and the [e_i : 0]. Explicitly,
S(x, w) = (x, w − Σx_i), so S^{-1}(y, w) = (y, w + Σy_i) and
E^{-1}S^{-1}E(y) = y / (1 + Σy_i). The proof then
needs a set X ⊂ K with |X| = |K| such that for every y ∈ X^m:

 (1) S^{-1}(E(y)) is an affine point, that is, it lies in E(K^m);
 (2) with x = E^{-1}S^{-1}E(y), T(e_i − x) ≠ 0 for every i, so that T is
     injective on the line through e_i and x.

Given such an X, the rest of Desrochers' proof is linear algebra and
counting, with no use of ℝ. Put D_i = X^m ∩ E^{-1}S E(T^{-1}(C_i)). The D_i
cover X^m. A line ℓ ⊂ X^m parallel to axis i is sent by E^{-1}S^{-1}E into a
line L through e_i, and T maps L injectively onto a line through p_i, so
|D_i ∩ ℓ| ≤ |C_i ∩ T(L)| < ℵ₀. Kuratowski's theorem (pure set theory) then
gives |K| = |X| ≤ ℵ_n.

Over ℝ, Desrochers finds X as a small interval, using continuity. Over an
arbitrary field, an algebraic choice replaces this. Let M be a matrix of
S^{-1}. Then M(y, 1) = (u(y), λ(y)), where u is affine-linear in y with
values in K^m and λ is affine-linear in y with values in K (with the
explicit S above, u(y) = y and λ(y) = 1 + Σy_i). Since
S^{-1}E(0) = E(0), u(0) = 0 and λ(0) ≠ 0. Condition (1) is λ(y) ≠ 0, and then
x = u(y)/λ(y). Condition (2) says the vector V_i(y) = λ(y)p_i − T(u(y)) is
nonzero. V_i(0) = λ(0)p_i ≠ 0, so some coordinate P_i of V_i is a polynomial
with P_i(0) ≠ 0. Let P = λ · P₁ ⋯ P_m. This is a polynomial in y₁, …, y_m with
P(0) ≠ 0, and (1) and (2) both hold wherever P(y) ≠ 0.

Let k₀ be the subfield generated by the coefficients of P. It is countable.
K is uncountable, so its transcendence degree over k₀ is |K|. Let X be an
algebraically independent set over k₀ with |X| = |K|. Take y ∈ X^m, let
z₁, …, z_r be its distinct entries, and write y_j = z_{σ(j)}. Then
Q(z) := P(z_{σ(1)}, …, z_{σ(m)}) is a polynomial over k₀ with Q(0) = P(0) ≠ 0,
so Q is not the zero polynomial. Since z₁, …, z_r are algebraically
independent over k₀, Q(z) ≠ 0, and so P(y) ≠ 0. ∎

*Novelty.* This is very probably known or folklore. Schmerl, *Partitioning
large vector spaces* (JSL 68, 2003), extends related point–line partition
theorems to vector spaces over other fields. Only its abstract was seen,
and it was not checked whether it covers clouds. The proof above is given
so that the CH reading below does not rest on a source we have not read.

**The finite shadow does see the field [proved].** Table §5. ℂ and the
algebraic closure of F_p((t)) are both algebraically closed fields of size
continuum. By Theorem E their cloud ladders are identical: three clouds iff
CH, four iff 2^ℵ₀ ≤ ℵ₂. Their finite shadows
differ: ℂ shows the 3 → 4 drop (at most 5/11), the other shows none (1/2).

**Reading.** The one step that the finite shadow found over ℝ is not a
trace of the continuum. It is a sum–product phenomenon: four pencils carry
no group law, so a configuration rich for all four needs a set that is
simultaneously additively and multiplicatively structured, and only fields
with large finite subfields (or a finite field at full size) have such
sets. Three pencils always carry a group (G × G), in every field, which is
why the three-cloud row never moves. This strengthens the first note §2: there, the
argument was that Hall's lemma reduces every finite shadow to counting;
here, a control experiment holds the infinite statement fixed and watches
the finite shadow change with the arithmetic of the field.

**Do polynomials over F_q relate to CH?** Not through the
cloud shadows. F_q[t] behaves like ℤ (the step is present, constant depending
on q), F_q behaves like a "too-structured" field (no step at full size), and
neither difference touches the cardinal arithmetic. The answer to "does the
F_q setting close the m ≥ 4 gap" is no: over F_q(t) the gap is [1/3, 17/35],
and over F_p it is [1/3, 7/15] at small scale, both wider than over ℝ.

## 6a. Why the function-field analogy cannot reach CH

The function-field analogy (F_q[t] in place of ℤ) is strong for questions
about arithmetic. The Riemann Hypothesis for curves over F_q is a theorem
(Weil), and it guides work on the classical case. It has nothing to offer
CH, for two reasons.

1. **CH has no arithmetic content [classical].** ZFC + CH and ZFC + ¬CH
   prove the same arithmetic sentences (see CONTINUUM-HYPOTHESIS-NOTES.md).
   Whatever the analogy transfers is finite counting, which holds with CH
   and without it. The cloud shadows are an instance: Theorem E holds the
   infinite statement fixed, and only the counting moves.
2. **The power set forgets the ring [proved].** Reading coefficients as
   base-q digits is a computable bijection F_q[t] → ℕ. So P(F_q[t]) is P(ℕ),
   and "is there a size between F_q[t] and its power set?" is CH itself. The
   completion F_q[[t]] = F_q^ℕ is homeomorphic to Cantor space. So the
   definable subsets behave exactly as they do for reals: subsets defined
   from the ring structure (ideals, subrings, zero sets) form definable
   families, and a Borel or analytic family is countable or has a perfect
   subset. Only the cardinality ℵ₀ of F_q[t] reaches the power set, and
   that is the same for every countable structure.

So, for CH, the polynomial setting is a different presentation of the same
countable set. This is the "Power Set applied to a countable set" root in
[DOES-CH-HAVE-AN-ANSWER.md](../DOES-CH-HAVE-AN-ANSWER.md).

## 7. Next concrete attack

For CH, the finite-shadows line is closed by §6 and §6a. The one remaining
question is about incidence geometry, not set theory:

1. **The F_p transition range 6/5 < β < 2.** The upper bound uses Vinh,
   which is sharp only for random-like sets; the lower bound is random
   sub-pencils. On the upper side, try the Cartesian-product incidence
   bounds of Murphy, Petridis, Pham, Rudnev and Stevens, which reach further
   into the middle range than Stevens–de Zeeuw. On the lower side, try
   multiplicative subgroups G: the grid G × G is 3-rich, and its fourth
   coordinate (y − 1)/(x − 1) lands in few values only if G meets its own
   affine images in many points, which the Heath-Brown–Konyagin bound on
   |G ∩ (G + 1)| controls.
