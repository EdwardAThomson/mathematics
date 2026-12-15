# Enumerating the hosts for a countable continuum index

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](./README.md).

2026-12-15. **[open] Candidate paper proof.** Revised after the
[J46 AI report](reviews/reports/J46-countable-host-preservation.md)
on 2d85bd4. Conditional on the inherited inputs. No human or formal verification. Based on main
`61f57503465c944c52ff3ff744d0c0b939bc8b5d`.
This separate construction uses the one-host arguments and certificate
method of [F](FINITE-SUCCESSORS-AFTER-OMEGA.md), the saturated chunk
argument of [R](ALEPH-OMEGA-PLUS-ONE-ROUTE.md) and the
[stage-1 iteration](reviews/J2-STAGE-ONE-ITERATION-NOTES.md).
The proposed preservation lemma below can be checked on its own.

## 1. Scope

Fix a recursive well-order of type α+2 with α ≥ 2 whose well-ordering
is provable in ZFC. In L write
K = ℵ_{α+1}. The candidate conclusion is a parameter-free Π²₁
sentence A for this fixed order such that

    ZFC ⊢ A → c = ℵ_{α+1},
    Con(ZFC) → Con(ZFC + A).

The display assumes ZFC proves the specified program presents such
a well-order. For an externally well-founded presentation with this
hypothesis G left unproved, work over ZFC + G for soundness and use
Con(ZFC + G) → Con(ZFC + G + A) for realization. G passes to L and
through forcing by arithmetic absoluteness and ordinal ranks.

This is a separate sentence for each fixed recursive presentation.
Section 6 explains the scope for other presentations. Concrete examples
include α = ω³ and α = ω^ω with their ordinary finite-term presentations.
The preservation lemma itself just uses countability in L.

The idea is to work at *all* successor hosts below K, starting at ω₂.
A family of ω₂ almost-disjoint subsets of ω₁ is already available in L. At a limit
of hosts we read countable chunks of earlier bits directly. Each cut
in the plain product needs only finitely many successive factorizations,
even when the order type of the host list is large.

## 2. The rule for choosing cofinalities

Let H be the cardinals λ = ℵ_β for successor indices 2 ≤ β ≤ α.
Give each a distinct natural number e(λ), for example the natural
number representing β in the chosen order. Use the ordinal order
of the cardinals for intervals and the natural order of e for priorities.
For λ = ρ⁺ set

- χ(λ) = ρ if ρ is regular.
- If ρ is singular, χ(λ) is the maximum of {ω₁} together with all
  η ∈ H below λ satisfying e(η) < e(λ).

The latter maximum is over a finite set. Each χ is regular uncountable.
In the singular case χ < ρ because ρ is a limit cardinal. All limit
indices here are countable and the corresponding limit cardinals have
cofinality ω.

**Priority observation.** On any nonempty interval of H let p have
least natural number e(p). Every larger λ (in cardinal order) in that interval satisfies
χ(λ) ≥ p. Also for any fixed p, all larger hosts except possibly the
finitely many with smaller natural number have χ(λ) ≥ p.

For example, consider a cut whose first three hosts in cardinal order
are a < b < c, and suppose c has the minimum priority number on the
entire interval and a has a smaller number than b. First handle all
hosts above c as one closed factor, then c. On the remaining interval
[a,c) take a as the next minimum and handle b before a. The priority
choice is local to the current interval.

## 3. One host

Use λ⁺ targets at λ, indexed by D_λ = λ⁺ × ω × ω₁. At a regular
predecessor take diamond on E^λ_ρ. At a singular predecessor take a
nonreflecting stationary slice S of E^λ_χ as in F §2: press down the
order types of a coherent Jensen square sequence above ρ. On the
limit points of any square club these types strictly increase, so the
constant slice is nonreflecting at every ordinal of uncountable
cofinality below λ. Use diamond on S. The square and diamond principles
in L are the classical inputs here.

For each ground A ⊆ λ the points correctly guessing A give a stationary
set. Two different A give bounded intersection. Reserve the set for
rank zero and assign the others by rank 1 + (ω₁·(ω·ξ+k)+γ) for
(ξ,k,γ) ∈ D_λ in the stage-respecting constructible order on ground
subsets of λ. This ordinal map is injective. Use least witnesses over
L_{λ⁺}, which contains all the relevant ground subsets of λ, and use
the corresponding level inside the final guard.

Let P_λ be the ground product of the club shootings, with supports
of size < λ. Fields are closed bounded subsets of λ missing their
target and ordered by end-extension. Allow deletion of any one field.
The product is < χ-closed by appending suprema. In L it has size at
most λ⁺ by GCH.

**Local lemma.** Consider a preliminary extension keeping λ regular,
adding no ordinal sequences shorter than λ, and preserving the targets
and spare set at λ stationary. The ground P_λ is < λ-distributive
there and preserves an omitted target. No assumption about preservation
of λ⁺ by the preliminary forcing is used. Conditions are still ground
objects since their codes require ≤ ρ ordinals, including the indices.

**Regular ρ.** Take a size-ρ elementary model M closed under sequences
of length < ρ with ρ ⊆ M and δ = M ∩ λ in the spare set, or in the
omitted target for stationarity. Include the starting condition, the
list of ρ dense open sets or club name, the target family and the
chosen set. Such models arise at cofinality-ρ limits of a continuous
λ-chain with closed successors, using ρ^{<ρ} = ρ. Meet all dense open
sets in M by a descending ρ-sequence in M (each proper initial run
belongs to M). At proper limits use < ρ closure. Each support in M
is contained in M. Bounds on intersections with the chosen set for
all used fields are therefore below δ. At every used field the
maxima are cofinal in δ by the corresponding dense sets in M.
Append δ on the union support of size ≤ ρ. This meets the list or
forces δ into the named club by deciding points cofinally in δ.

**Singular ρ.** Choose regular τ_l cofinal in ρ strictly above χ,
with τ_l^{<τ_l} = τ_l by GCH in L and the sequence assumption.
Partition ρ dense open requirements into countably many groups of
these sizes. For one group take a size-τ_l model closed under shorter
sequences containing the data and all ordinals below τ_l. Its
supremum δ in λ has cofinality τ_l. Interleave the common successor
maxima of the active fields with points of a club in δ avoiding S,
exactly as in F §2.1. After each dense requirement the bound on all
current maxima is in the model below δ, so one can append a successor
in the model above the next club point and this bound. Arrange
cofinality in δ. Proper limit suprema lie on the avoiding club and
the last supremum δ misses S by cofinality. Countable closure joins
the groups.

For preservation take a size-ρ model M containing ρ as a subset with
δ = M ∩ λ in the omitted target. As in F §2.2 use square at ρ.
On our constant slice otp(C_δ) = ν₀ ≤ ρ, with cf(ν₀) = χ.
Since cf(ρ) = ω < χ, we have ν₀ < ρ, hence ν₀ ∈ M. Take in M a cofinal
sequence of length χ in that order type. Each proper initial segment
of the corresponding entries in C_δ is recovered from C_β at a later
limit point β < δ by coherence, hence belongs to M. Decide club
points above these entries by fixed choices in M and append common
successors above the entries and all current maxima. At proper limits
append suprema of cofinality < χ when new. The proper runs belong
to M by recursion from the initial segments. Each support in M has
a uniform bound below δ on all its target intersections with the
omitted set. Append δ at the end on the union support. This forces
δ into the named club. ∎

## 4. The preservation lemma for a countable list

Let P be the full ground product of these P_λ, keeping the individual
support bounds. The following arguments include a single deletion.

**Tail claim.** For every a ∈ H the product on [a,K) adds no sequences
shorter than a, preserves a regular and preserves an omitted target
at a.

Start with [a,K). Choose the host p of least priority number there.
Force the part strictly above p first. By §2 this is < p-closed in L
and consequently preserves stationary subsets of p. For the latter
fact build a descending sequence deciding increasing points of a club
name for p steps, taking bounds at proper limits. The limit suprema
form a ground club and a hit is forced into the named club by its
corresponding bound. No endpoint bound is needed. Now force P_p by
the local lemma. The combined factors add no sequences shorter than p
and preserve p regular and an omission there.

If p > a, repeat on [a,p) in this intermediate extension. Every cardinal
and stationary set at a host below p is unchanged, and every sequence
of ground objects of length < p is ground by a ground well-ordering.
Thus closure of the next upper interval holds for the **ground**
product: the chains requiring bounds are ground chains. All products
are factored only into finitely many ground subproducts at each split.
The new priority minimum is strictly smaller as an ordinal cardinal.
There is no infinite strictly decreasing sequence of ordinals, so
after finitely many splits the minimum is a. Composing the finitely
many distributivity conclusions proves the claim. In particular at
no point do we require the whole tail above an arbitrary a to be
< a-closed.

**Cardinals.** Induct upwards on the cardinals through K in the full
product. Countable closure preserves ω₁. At a limit cardinal use the
supremum of preserved cardinals. At λ = ρ⁺ with ρ singular of countable
cofinality, the L enumeration of ρ^ω of length λ still exhausts the
countable sequences. Collapsing λ would contradict König, since ρ is
still a cardinal of cofinality ω.

At λ = ρ⁺ with ρ regular, first use the tail claim at λ, or the
empty tail if λ = K. If ρ is a host, P_ρ is λ-cc there: supports
have size < ρ, the ground values per field number at most ρ, and
ρ^{<ρ} = ρ is preserved. Thin a λ-family to a Δ-system and equal
root values. Unions of two ground conditions are ground. The product
strictly below ρ has ground size ≤ ρ, since it has countably many
factors each of size ≤ ρ and ρ^ω = ρ in L. Thin to a common value
of this smaller part. If ρ = ω₁ there is no lower factor. Thus λ
remains regular. The same chain condition preserves any omitted
target at such a λ. Finally |P| ≤ K^ω = K in L, so K⁺ and above
are preserved. Preservation of all ground regular cardinals gives
cofinality preservation by ground cofinal maps.

**Closed factor lemma (J46, FIX 3).** Let λ = ρ⁺ at a singular
predecessor and work after the tail at λ, with λ regular and
T ⊆ S still stationary. Retain the coherent square sequence and
constant slice of §3. If Q has lower bounds for descending sequences
of lengths ≤ χ in this model, Q preserves stationarity of T.

Fix q forcing that D is club in λ. Take a sufficiently large elementary
submodel M of H(Θ) of size ρ containing the data, with ρ ⊆ M and
δ = M ∩ λ ∈ T. Indeed, take a continuous chain of length λ of such
size-ρ models with strictly increasing intersections with λ. These
intersections are initial segments by surjections from ρ, and form
a club. Include fixed choice functions for lower bounds and for
extending below q to force a point of D above a given ordinal < λ.

Choose in M an increasing cofinal map h from χ into ν₀ as in §3.
Write t_i = C_δ(h(i)) in increasing enumeration. For each i < χ
the sequence through t_i belongs to M. Choose a limit point β of
C_δ between t_i and δ, possible since cf(δ) = χ > ω. Then β ∈ M
and C_β is the required initial part by coherence. Restrict its
enumeration along h through i inside M.

Starting at q, use the fixed extension function at stage i to
force a point d_i of D above t_i. At proper limits use the fixed
lower bound function. Each proper run is definable in M from the
corresponding initial part of t and these functions, so d_i ∈ M
and d_i < δ. A final bound at χ forces D ∩ δ cofinal in δ, hence
δ ∈ D. This works below every q. ∎

This proof needs no closure of M under countable sequences. The
alternative estimate μ^{<χ} < λ for every μ < λ in J46 §1.10
cannot be used at μ = ρ, since ρ^ω = λ in L and the tail preserves
these sequences and cardinals.

**Omission above a singular predecessor.** Fix λ = ρ⁺ in H with ρ
singular and the omitted target T ⊆ E^λ_χ. After the tail claim at λ,
T is stationary. Choose the host b = χ⁺ < ρ. Among the lower hosts
take first the subproduct on those η > b with e(η) > e(b).
Each has χ(η) ≥ b by §2. This ground subproduct is < b-closed even
after the tail, since the tail added no sequences shorter than λ.
It preserves regularity of λ by projection from the already proved
cardinal result for the full product with this deletion.

Apply the closed factor lemma to this subproduct Q, since χ < b.
The factors left over are the
hosts ≤ b and finitely many exceptions with smaller priority numbers.
Their ground product has size < λ: the first part has size ≤ b⁺
by GCH, and each exception has size < ρ since ρ is a limit cardinal.
They preserve T by the chain condition. This proves the preservation
lemma. ∎

## 5. From the product to the witnesses

**Bits.** At each host switch the ground fields by countable partial
bit assignments on D_λ, as in F §3. Use the product over all hosts.
A stronger condition respects every earlier field except where its
new bit is explicitly zero. The plain product with all the bit
forcings projects onto this order by the identity: in a lift restore
the source fields at the new zeros. Only countably many fields per
host are affected. Below a zero use the corresponding deletion
projection. At a one, refining that field meets any prescribed ground
dense set. Force the plain club product first and all bits last in
the preservation proof. The latter form one countable-partial-function
forcing on the tagged union since H is countable and there are no
new countable sequences. It is countably closed and ω₂-Knaster by
CH. Preservation descends through the projections. The ones are
exactly the nonstationary targets. The switched model still has CH
and K^ω = K.

**A uniform family at each required size.** We need λ binary
ω₁-sequences for each host λ and K slots of countably many sequences
for the final switches. Define the following rule at any such size
s = ρ⁺.

- At s = ω₂ use an ordinary ground almost-disjoint family of length
  ω₂ on ω₁. This is available in L by coding countable initial
  segments of all ground binary ω₁-sequences under CH. It is used
  for club codes only, since K ≥ ω₃.
- If ρ is a successor cardinal ≥ ω₂, use the ordinary sections
  γ ↦ Z_ρ(ξ,k,γ) of the bits at host ρ, ξ < s and k < ω.
- If ρ is singular, choose a strictly increasing cofinal sequence of
  hosts η_i below ρ by the fixed order presentation. For example,
  at step i take the least successor index above the previous choice
  and the first i enumerated indices below the limit, starting at
  least at index 2. The product of the η_i⁺ has size s in L by
  König and ρ^ω = s. Let f(ξ,k) be its branch of constructible rank
  ω·ξ+k. This is definable over L_s since every branch and its
  predecessor enumeration have hereditary size ≤ ρ in L. At i use
  the canonical ground bijection p_i of the first i+1 factors onto
  η_i⁺. The output at γ is one iff infinitely many i have

      Z_{η_i}(p_i(f(ξ,k) ↾ (i+1)), 0, γ) = 1.

In the last two cases take k = 0 for club decoders. Use all k for
the final switches. The rule reads only raw bits of strictly lower
hosts at each club decoder. No sequence is computed by iterating
decoders through a transfinite recursion.

For clarity, the selection of η_i takes the first i entries of an
enumeration of **all** earlier indices in natural-number order, then
the ordinal successor of the maximum of these, the previous choice
(if present) and index 1. This stays below the limit and is cofinal.
The branch order has type exactly s. A branch lies in L_s and has
fewer than s predecessors by the stage-respecting order and regularity
of s in L. The enumeration of these predecessors is itself in L_s
by hereditary size. The whole product need not be an element of L_s.
Interpret the product by its membership formula there. When s = K,
use the label for K outside L_K to delimit the level.

For ordinary sections the finite-tuple Cohen projection is direct.
For chunks, different γ use disjoint coordinates and distinct branches
have disjoint tails at fixed γ. As in R §3.2, cover the selected
chunks on every touched γ, and lift fresh γ by assigning the private
tails. This is a dense saturated projection onto the finite Cohen
product. Its quotient is countably closed: a countable descending
sequence is ground over the pre-bit model since the finite product
adds no countable sequences. The saturated union projects to the
union assignment, which is in the generic by the dense extend-or-conflict
test. More precisely, for a fixed finite tuple partition the bit domain
into the union of **all** coordinates read by that tuple and its
complement. Only the complement may be put first by this argument.
The plain product adds no sequences shorter than ω₂ by the tail
claim, and the complement forcing is countably closed. Thus the
Cohen conditions, ground dense isomorphism for Jech forcing and
countable tree approximations are unchanged. Apply the finite Jech
product theorem over this intermediate model before using the
quotient. Any failure of Suslinity witnessed by an uncountable
chain or antichain in the projected model persists in the full
extension, since ω₁ is preserved and the decoded trees are the same. The sections at
each required size are therefore pairwise distinct. For the top slots
the ground Jech decoding gives Suslin finite products in the tuple
extension and they survive the countably closed quotient by [R §3.2](ALEPH-OMEGA-PLUS-ONE-ROUTE.md#32-mutual-genericity-proved). These properties descend
to the switched model. Joint independence between different sizes
is unnecessary.

**Club and switch codes.** Apply F §§4–5. For each host use the
sets of ground codes for the countable initial segments of the
distinct sections. The fixed ground bijection from countable binary
strings onto ω₁ applies since no reals were added. These unbounded
sets B_ξ have pairwise bounded intersections. Code each active club
C ⊆ λ by Y ⊆ ω₁ with ξ ∈ C iff Y ∩ B_ξ is bounded. The countable
protected sides of F suffice since a countable union of bounded
subsets of ω₁ is bounded. The countable-support product is countably
closed and ω₂-Knaster by equal root stems and CH, preserving all
target states and the Suslin products.

Code all Y by reals using the fixed ground almost-disjoint family
on ω. The finite-support product is Knaster at ω₁ and has size
≤ K. This preserves the unused products and K^ω = K. Run #112
once at length K, processing each real with a Cohen partner, tree
switches and a subsequent real code of the witnesses. Regularity
bounds each countable name support below K and there are at most
K nice names per prefix. The schedule and K fresh partners give
c = K. All marker states persist.

## 6. The sentence and its scope

For precision take a fixed recursive presentation whose well-ordering
ZFC proves, and use only this class in the unconditional scheme.
The domain, comparison and terminal indices are arithmetically
specified. The fixed program number is a numeral. Inside ZFC define
α as the order type below the penultimate element. If well-foundedness
is only an external assumption, this note asserts the argument over
ZFC augmented by that well-ordering assumption, without a claim of
eliminating the additional hypothesis.

Use the [#113 guard](reviews/J2-COHERENT-CERTIFICATE-GUARD-NOTES.md)
on a labelled constructible hierarchy. A real codes the countably
many cardinal labels in the given order. Test ω at the first index,
the next constructible cardinal at successors, and supremum at
limits. Use universal ambient injection challenges at successors.
Here the census first gives c ≥ K_V = ℵ_{α+1} in the ambient
universe. Write K_L for the constructible value. Then K_L ≤ K_V,
and the genuine labelled L_{c+ω} exists. Conversely a valid code
uses **all** reals as distinct labels. Its collapse L_θ has height
θ ≥ c by cardinality. Consequently it contains every constructible
bijection witnessing noncardinality below K_L, by H_{K_L}^L = L_{K_L}.
No constructible cardinal can have a spurious bijection there.
Induction along the presentation thus forces the listed ordinals
to be the true L-cardinals. Even θ = K_L cannot give a valid code,
since the terminal label must represent K_L itself. Evaluate ground
definitions over the specified levels, independently of θ. A set of
reals J can code any ambient injection on a designated pair of
successive labels, including one absent from L_θ.
Alignment identifies the ambient cardinals by induction. At a limit
label this is automatic by taking the supremum of the already aligned
earlier labels. No further injection test is needed there. For the
ground choices, the fixed order presentation belongs to L and each
finite prefix, ordinal rank and constructible initial-segment test
uses only represented labels. At a limit the finite prefix rule in
§5 is uniform in its natural-number arguments.

**Lower bound.** Negate the Σ²₁ census for c ≤ ℵ_α. A single set of
reals stores witnesses tagged by finite paths, starting at index α
with domain all reals. At zero require a countable enumeration,
allowing empty domains. At a successor require a well-order of the
current domain with a predecessor-index child for every strict
initial segment. At a limit require a countable cover by children
indexed by a cofinal sequence of earlier indices, using the fixed
order to choose them. Check containment, coverage, the exact segment
domains and the absence of real-coded descending sequences. Paths
are finite tuples of indices and real endpoints, coded by reals.
These are local number and real tests. Every descent in the index
order terminates. Well-founded induction proves the bounds, and
choice supplies witnesses conversely. No uniform satisfaction
predicate for a family of formulas is needed.

**Upper bound.** Use F §6 with one guessed pattern W restricted to
the labelled domains D_λ, and the uniform family rule in §5.
Use the fixed ground family at ω₂. For arbitrary guesses read only
strings in the ground encoder's domain and use the Jech union over
ground dense conditions contained in the guessed assignment. Check
actual clubhood, chains meeting every level below ω₁ and specialization
injective on comparable distinct nodes. There is no bottom cascade
in this version. All club codes go through ω₁ directly.

    ∀U,J,W ∀x ∃s ∀D [Valid(U) → (Align(U,J) ∧ Test(U,W,x,s,D))].

A real s designates a guessed one meeting every club challenge,
a guessed zero with a real decoding a disjoint club, or a top block
and switch witnesses for x and its partner. The layer, labels and
alternative are fixed before D. As in F, choice collects counterexamples
indexed by s into one universally challenged set of reals. The
remaining matrix quantifies over numbers and reals only. Conjoin
the lower bound to obtain A.

For the true pattern of ambient nonstationarity neither objection
works. Distinct inputs at the same block require opposite switches
on a common slot, which would specialize an uncountable chain into ω.
Least blocks inject the reals into K. Conversely in the constructed
model any incorrect pattern has a least erroneous host **in cardinal
order**, independent of its priority number. A false one is stationary.
At a false zero all bits used by the decoder are correct and the
real code works. On a correct guess use the scheduled witnesses. This
completes the proposed argument subject to the stated inputs. ∎

**Literature context (J46, FIX 8).** For square and reflection see
[Cummings–Foreman–Magidor (2001)](https://dblp.uni-trier.de/rec/journals/jml/00010M01.html).
[Easton's lemma, 6.6.13](https://home.mathematik.uni-freiburg.de/maxwell/coursenotes-settheoryandindependenceproofs.pdf#page=107)
gives the classical closure and chain-condition comparison. §4 proves
the ground-product factorization separately. Compare the coding in
[Fischer–Friedman–Zdomskyy](https://www.logic.univie.ac.at/~vfischer/coding_k_final.pdf)
for projective well-orders with large continuum. For context on the
complexity question see [Woodin–Steel Σ²₁ absoluteness under CH and
large-cardinal hypotheses](https://www.saattrupdan.com/notes/sigma2_1-absoluteness.pdf).
Those hypotheses are outside this construction over L. No optimality
or priority claim is made.

## 7. Independent referee checklist

Review §4 first. Record the source revision and separate HOLDS, FIX,
FAILS and NOT CHECKED.

- [ ] Test the priority rule against an order with infinitely many
  limit points. Does every interval split really use ground products?
- [ ] Check the local lemma for singular ρ and arbitrary regular χ < ρ,
  especially initial segments of length greater than ω and the ground
  status of conditions after forcing above the cut.
- [ ] Audit cardinal preservation before using regularity in the
  omitted-target argument. Check b = χ⁺ and the exceptional factors.
- [ ] Verify the direct start at ω₂, including availability of the
  ground coding family. Check separation of the ordinary, chunk
  and final-tree requirements, and transfer through projections.
- [ ] Check the label guard, variable index census, normal form and
  the scope of the well-ordering assumption. Test α = 2, ω, ω², ω³
  and ω^ω separately.
- [ ] Distinguish the plain preservation lemma from the full pricing
  theorem if an inherited coding or iteration argument fails.
