# Does the continuum hypothesis have a real answer?

**Written 2026-12-04.** A review of all the
continuum-hypothesis (CH) work in this folder, written to answer one
question. Everyone agrees that ZFC cannot settle CH. The question here is
different: *is there some truth to CH, or is it essentially meaningless,
because forcing can make it true or false at will?*

A plain-language companion for general readers is
[WHY-CH-FLOATS.md](WHY-CH-FLOATS.md).

Nothing in this note is new mathematics. It collects results argued in
the notes listed in §9 and says how much weight each one can bear.

**Status labels.** Every claim carries one of these.

- **[known]**: in the published literature (cited, or classical and
  cited from memory where marked).
- **[Lean]**: kernel-checked in Lean, with a build receipt.
- **[AI-refereed]**: a written proof in this project, checked by an
  independent AI reviewer (a different model, or a separate session that
  did not write it), with its findings applied. *No result here has been
  checked by a human referee.* "AI-refereed once" means one such check.
- **[paper]**: a written proof in this project, checked only by its
  author.
- **[open]**: no proof.
- **[view]**: an interpretation or position, not a theorem.

## 0. The short answer

1. **Forcing makes CH true or false for free, but it does not make CH
   meaningless by itself.** Forcing equally moves "there is a
   non-constructible real", which most set theorists think is plainly
   true. Being movable by forcing shows that CH is not fixed by the
   axioms. It does not show that there is nothing to be right about.
   **[known; view]**
2. **The pricing results do give a precise answer to a narrower question:
   is any value of the continuum special?** On consistency strength and on
   symbol length, CH and ¬CH tie exactly. On *definability*, CH is the
   unique value with a cheap certificate: one set of reals (a Σ²₁
   sentence) can certify `c = ℵ₁`. ¬CH, and each specific value `ℵ₂`,
   `ℵ₃`, …, `ℵ_n`, each needs a sentence that speaks about *every* set of
   reals (Π²₁), and all of these cost the same. So pricing singles out CH
   and nothing else. **[mixed: see §3]**
3. **But what the price rewards is smallness, not truth.** The same
   measure prefers the smallest value of every cardinal it is applied to,
   and for the same reason it prefers `V = L`, which almost nobody accepts.
   The forcing-axiom side prices by the opposite principle, maximality,
   and gets `c = ℵ₂`. The two prices disagree, and neither is a proof.
   **[view, built on theorems]**
4. **Restricted to what can be named, CH splits in two, and the
   cheap part of each half needs no large cardinals.** Definable *sets* of
   reals behave as CH says: in ZFC alone, every Borel or analytic set is
   countable or as big as the continuum. Definable *functions* behave as
   ¬CH says: in ZFC alone, Freiling's dart argument wins against every
   Borel or analytic rule, and in some universes where CH holds it wins
   against every rule anyone can write down. CH itself sits between the
   two, in sets and functions nobody can write down. Large cardinals only
   push the same pattern up to more complicated definitions (§0a).
   **[known + project results; see §0a and §4]**
5. **So the honest answer is: CH has no answer that anything we can name
   or price will fix.** Each piece of CH that can be named has a definite
   answer, and those answers point in different directions. What is left
   is a question about arbitrary, unnameable subsets of the reals. Whether
   *that* question has a fact of the matter depends on whether one accepts
   a single intended universe of sets. This project's working view is that
   it does not. That is a position the theorems support but do not prove.
   **[view]**

The rest of the note sets this out.

## 0a. The picture without large cardinals

Large cardinals (Woodin cardinals and the like) and clever forcing
constructions say nothing about how ordinary people think numbers behave.
So it matters that the main pattern of this note does not need them. Here
it is in order of cost.

| what you assume | what you get | status |
|---|---|---|
| ZFC only | Every Borel or analytic set of reals is countable or has the size of the continuum (Cantor–Bendixson, Alexandrov–Hausdorff, Suslin). Every set you could reasonably draw or describe with a limiting process obeys CH. | **[known]** |
| ZFC only | Freiling's darts win against every Borel or analytic rule `x ↦ f(x)` (countable `f(x)`): almost every pair of darts misses. So the anti-CH intuition holds for every rule of that kind. | **[known: Fubini; project write-up in the Freiling-darts note, §2]** |
| ZFC only | Nothing finite depends on CH: no arithmetic fact and no Busy Beaver value. Assuming CH proves nothing new about sets of whole numbers. Assuming ¬CH proves nothing new there at `Σ¹₂` or below; its first new consequence, at `Σ¹₃`, is that some real is not constructible (§2). | **[known]** |
| ZFC only | The pricing asymmetry: a statement about sets of whole numbers ("every real is constructible") already implies CH, while ¬CH and every value `ℵ₂, ℵ₃, …, ℵ_n` need a statement about *all* sets of reals (§3). Without large cardinals the gap is a whole order of logic. | **[paper / AI-refereed: §3]** |
| ZFC only | In `L` plus `ℵ₁` Cohen reals, CH holds and Freiling's darts beat every rule definable from ordinals and a real. | **[paper: the Freiling-darts note Thm 5]** |
| one inaccessible cardinal (consistency only) | Solovay's model: it is consistent with ZFC (and with CH) that *every* set of reals definable from ordinals and reals is countable or contains a perfect set, and is Lebesgue measurable. Dropping choice, it is consistent that this holds for *all* sets of reals. The inaccessible is needed (Specker, Solovay). | **[known]** |
| infinitely many Woodin cardinals | The same is a *theorem*, not just consistent, for every projective set; and with more, for every set in `L(ℝ)` (full AD there). | **[known]** |

**Should anyone outside set theory care about the large cardinals?** For
the question "does CH have a real answer?", mostly no. The cheap rows
already give the whole shape: simply describable sets obey CH, simply
describable rules obey the anti-CH intuition, and nothing finite cares. The large
cardinals add two things only. They push the same pattern up from
"describable by a limit process" to "describable at all in second-order
arithmetic", and they make CH's second-order route ("every real is
constructible") unavailable, which narrows the pricing gap from a whole
order to one quantifier. Both are refinements about which invisible sets
exist, not changes to the picture. **[view]**

This also fits the complaint that Cantor's notion of size is not
intuitive (§6). The parts of CH that an ordinary person could test are
settled cheaply. What remains open is about objects no one can exhibit.

## 1. Three questions that get mixed up

"Is CH true?" can mean three things.

- **(Q1) Does ZFC decide CH?** No. Gödel (1938) showed CH is consistent
  with ZFC, Cohen (1963) that ¬CH is. **[known]**
- **(Q2) Is one answer privileged by some measure we can compute?** For
  example cost, simplicity, or what it lets us prove. This is what the
  project's "pricing" studies (§3).
- **(Q3) Is CH about anything definite at all?** Or does its truth value
  vary between equally legitimate readings of "set"? This is a question
  about which totalities one takes to be real (§5).

(Q1) is settled. The interesting content is in (Q2) and (Q3).

## 2. What forcing does and does not show

**What it shows.**

- `2^ℵ₀` can be forced to be any cardinal `κ` of uncountable cofinality,
  starting from a universe with GCH (Solovay, Easton). So `ℵ₂`, `ℵ₁₇` and
  `ℵ_{ω+1}` are all possible values. `ℵ_ω` is not: König's theorem says
  the continuum cannot have countable cofinality. **[known]**
- Deciding CH either way costs nothing in consistency strength. `V = L`,
  CH, ¬CH and Martin's axiom with ¬CH are all exactly as safe as ZFC.
  Even `c = ℵ₂` via the bounded proper forcing axiom costs only a
  reflecting cardinal, well below a Mahlo. **[known; collected in
  [`proofs/AXIOMS-THAT-DECIDE-CH.md`](proofs/AXIOMS-THAT-DECIDE-CH.md)]**
- Nothing finite depends on CH. `ZFC + CH` and `ZFC + ¬CH` prove the same
  arithmetic sentences, so no Busy Beaver value and no fact about
  computation can depend on it. Further, every statement about sets of
  natural numbers that ZFC + CH proves, ZFC already proves: CH can be
  forced without adding any real (Proposition A of
  [`proofs/AXIOMS-THAT-DECIDE-CH.md`](proofs/AXIOMS-THAT-DECIDE-CH.md) §4a). So CH carries no information about the
  reals as individual objects. The same is not true of ¬CH: it implies
  that some real is not constructible, a `Σ¹₃` statement that ZFC does not
  prove. At `Σ¹₂` and below neither CH nor ¬CH proves anything new
  (Shoenfield absoluteness). **[known; the proposition is a standard
  argument written out here]**

**What it does not show.** "Forcing can make it go either way" is also
true of statements most mathematicians regard as obviously true, such as
"there is a real number that is not constructible". So forceability
alone is not a test of meaninglessness. The note on the ladder without completed infinity
proposes a sharper test: *does the answer change between models that agree
on everything you treat as real?* For Busy Beaver values it does not,
because those models share the natural numbers. For CH it does, provided
you treat no single universe of sets as the real one. So CH is
**indefinite** relative to some stances, which is weaker than meaningless:
each reading still assigns CH a value, and formulas that mention CH still
name definite numbers in each reading. **[view, with the test made
precise in that note]**

## 3. The price list

A *route* to a statement `S` is a sentence `A`, consistent with ZFC, such
that `ZFC + A` proves `S`. The project priced the cheapest routes to CH
and to ¬CH on three scales ([`proofs/CH-PRICE-BOTH-SIDES.md`](proofs/CH-PRICE-BOTH-SIDES.md)).

### 3.1 Two scales tie

| scale | CH | ¬CH | status |
|---|---|---|---|
| symbols in Rayo's language, shortest known form | 535 | 538 (one "not" more) | **[paper; counted by script]** |
| consistency strength | ZFC | ZFC | **[known]** |

A sentence and its negation always tie on symbols up to one "not", so the
first row could not have come out otherwise. "`c = ℵ₂`" takes 1,235
symbols, and Martin's axiom for `ℵ₁` dense sets, the standard route to
¬CH, takes 1,218. **[paper; script]**

### 3.2 Definability does not tie

Place each route in the hierarchy of second- and third-order sentences:
`Σ¹_k`, `Π¹_k` quantify over sets of natural numbers; `Σ²₁` means "there
is a set of reals such that …"; `Π²₁` means "for every set of reals …".

| value of the continuum | cheapest kind of route | status |
|---|---|---|
| `ℵ₁` (CH) | `Π¹₃` over ZFC ("every real is constructible"); `Σ²₁` with large cardinals (CH itself) | **[paper; ingredients known]** |
| ¬CH, unspecified | `Π²₁`; there is no `Σ²₁` route | **[paper; the no-`Σ²₁` half is the easy half of Woodin's Σ²₁ argument]** |
| `ℵ₂` | `Π²₁`, at ZFC strength | **[AI-refereed]**, by one AI review plus an independent re-review of the repairs (counted as one confirmation) |
| `ℵ₃` | `Π²₁`, at ZFC strength | **[AI-refereed]**, same as `ℵ₂`; cited lemmas of Fischer–Friedman–Zdomskyy checked against the source |
| `ℵ₄` | `Π²₁`, at ZFC strength | **[AI-refereed once]**, 0 failures |
| every finite `ℵ_n`, `n ≥ 5` | `Π²₁`, at ZFC strength | **[AI-refereed once]**, 0 failures; one order-theoretic step **[Lean]** |
| `ℵ_ω` | impossible | **[known]** (König); **[Lean]** |
| `ℵ_{ω+1}` | `Π²₁`, at ZFC strength: the ZFC upper bound plus a stage-0 forcing lemma (Lemma M) | **[AI-refereed twice]**, 0 failures in either review; the fixes from both applied (second review 2026-12-14) |
| `ℵ_{ω+n}`, each finite `n ≥ 2` | `Π²₁`, at ZFC strength | **[AI-refereed once]**, 0 failures (2026-12-15); the inputs it reuses from the earlier routes still await an independent check |
| `ℵ_{ω·2+1}` | `Π²₁`, at ZFC strength | **[candidate; AI-refereed once]**, 0 failures (2026-12-15); conditional on the same inherited inputs |
| `ℵ_{α+1}`, each recursive `α ≥ 2` (one sentence per fixed recursive presentation of `α`) | `Π²₁`, at ZFC strength | **[candidate; AI-refereed once]**, 0 failures, 8 fixes applied (2026-12-15); conditional on the same inherited inputs; would cover every row above from `ℵ₃` on |

**Update, 2026-12-15.** The routes now reach past the first singular
cardinal: `ℵ_{ω+1}` has had a second, independent AI review, and new
paper proofs give `Π²₁` routes to `ℵ_{ω+n}` for every finite `n`, a
candidate route to `ℵ_{ω·2+1}`, and a candidate scheme that handles
`ℵ_{α+1}` for every recursive ordinal `α ≥ 2` at once, by enumerating
countably many coding hosts. All of these are on paper and
AI-refereed; none has been checked by a human, and none is in Lean
(Mathlib has no forcing). What is in Lean is listed in
[`lean/LEAN-COVERAGE.md`](lean/LEAN-COVERAGE.md); for this table that is
König's `c ≠ ℵ_ω` and one order-theoretic step of the finite-`ℵ_n` route.

A literature search found no earlier `Π²₁` route to `c = ℵ_n` for
`n ≥ 2`. Definable well-orders of the reals with a large continuum are
known (Harrington 1977; Hoffelner, arXiv 2506.12393), by other methods.
So the novelty claimed is for the *pricing*, not for the forcing.
**[known: those papers; claim of novelty: our search only]**

### 3.3 What the asymmetry means

**What is a theorem.** `c = ℵ₁` is the only value of the continuum that a
single set of reals can certify. Every other value, and ¬CH itself, needs
a statement about all sets of reals, and with the routes now in hand
every finite value above `ℵ₁` costs exactly the same as bare ¬CH.

**Two consequences, one for each side.**

- *For CH:* if pricing by certificate complexity is a guide to truth,
  CH wins, by a whole order without large cardinals and by one quantifier
  type with them.
- *Against any particular alternative:* the price gives ¬CH no preferred
  value. If CH is false, the price list does not say whether the continuum
  is `ℵ₂`, `ℵ₃` or `ℵ₁₇`. A believer in ¬CH has to get the value from
  somewhere else.

**Why it is not a proof of CH.** **[view]**

1. It is essentially Woodin's Σ²₁ argument from the 1980s. Under large
   cardinals, CH decides every `Σ²₁` question that forcing can decide,
   and decides it the same way everywhere. Woodin himself later argued for
   ¬CH (through Ω-logic) and then for `V = Ultimate L`, which implies CH.
   So this argument alone has not settled expert opinion. **[known;
   Koellner's survey "The Continuum Hypothesis" (SEP) describes the
   history]**
2. It rewards smallness. The measure prefers the least value of any
   cardinal characteristic, and for the same reason prefers `V = L`.
   That is an Occam-type principle.
3. The rival principle, maximality, has its own theorem at a different
   level. Woodin's axiom (\*) makes the `Π₂` theory of
   `(H(ω₂), ∈, NS_{ω₁})` as large as possible, and implies `c = ℵ₂`
   (Asperó–Schindler, Annals 2021). So CH is "maximal" for a smaller,
   lower fragment and `ℵ₂` for a larger, higher one. **[known]**
4. The serious camps agree on everything below CH. Both the forcing
   axioms (`c = ℵ₂`) and `V = Ultimate L` (CH) imply that all projective
   sets are well behaved. Their first disagreement is CH itself. **[known]**

**So, is the pricing the answer?** It is *an* answer to (Q2): CH is the
canonical value under one natural measure, and no other value is canonical
under it. It is not an answer to (Q3), because the measure itself is a
choice.

## 4. CH restricted to what can be named

The second family of results asks what happens to CH when every set and
function involved must have a definition ("a name"). This is where the
project's naming theme meets CH.

| nameable version of a CH statement | result | which way it points | status |
|---|---|---|---|
| Every definable uncountable set of reals has the size of the continuum | True for Borel and analytic sets in ZFC; consistent for all sets definable from ordinals and reals from one inaccessible (Solovay); a theorem for projective sets under large cardinals (projective determinacy) | **CH-like**: no definable set of intermediate size | **[known]** |
| Every real is named by a countable ordinal ("compression", a second-order sentence that implies CH) | At level 1 the compressible reals are exactly the constructible ones, in every universe. With infinitely many Woodin cardinals only *countably* many reals are compressible, whether CH holds or not | **detached from CH**: large cardinals refute compression but leave CH open | level 1: **[paper]**; large-cardinal case: **[paper; ingredients known]** |
| Which second-order sentences imply CH | None of complexity `Σ¹₃`; "every real is constructible" (`Π¹₃`) does | the threshold is exact | **[paper; ingredients known]** |
| Conjecture: any `Π¹₃` sentence implying CH implies that one real constructs all reals | Reduced to Question F (does a "forcing-flat" universe exist?) | would make the second-order route to CH just "`V` is `L[r]`" | reduction **[AI-refereed]**, conjecture **[open]** |
| Freiling's darts with *nameable* functions | A theorem in suitable universes, consistent with CH. The level-2 game is won iff some real is not constructible. In `L` + `ℵ₁` Cohen reals, CH holds and no function definable from ordinals and a real defeats the darts | **¬CH-like for functions, while CH stays true** | main theorem **[paper]**; the large-cardinal-free lower bound (Thm 29) **[AI-refereed]** |
| A nameable (`Δ¹₂`) ultrafilter on `ℕ` | Forces the left half of Cichoń's diagram (`add`, `cov` of measure and category, `𝔟`) to `ℵ₁`, with witnesses from one inner model. The right half and `c` stay free (a nameable ultrafilter exists with `c = ℵ₂`) | **a CH-shaped fragment, not CH** | the numbers: **[known]** (Schilhan 2022); the local witnesses: **[AI-refereed]** |
| CH on a part–whole scale (numerosity) | Trivially false: `ℕ ⊊ ℕ ∪ {x} ⊊ ℝ` gives a size strictly between | a different question, not an answer to Cantor's | **[paper]**, elementary |
| "Negligible in every length-extending numerosity" vs "fewer than continuum many" | Equivalent to `non(N) = c`; CH implies it, the random-real model refutes it | agrees with CH under CH, can come apart without it | **[paper]** |

**The reading.** Every nameable shadow of CH gets a definite answer. But
the answers do not line up.

- For *sets* of reals, the definable world looks like CH: no Borel or
  analytic set has intermediate size (ZFC), and under large cardinals no
  projective set does. Without large cardinals this can fail higher up:
  after adding `ℵ₂` Cohen reals to `L`, the constructible reals form a
  `Σ¹₂` set of size `ℵ₁ < c`. **[known]**
- For *functions and orderings* of the reals, the definable world looks
  like ¬CH. Freiling's symmetry intuition is correct for every Borel or
  analytic rule (ZFC), and in some universes, including some where CH
  holds, for every function anyone can write down. It is not a ZFC
  theorem at that generality: in `L` a definable well-ordering of the
  reals defeats the darts. And under
  large cardinals there is no projective well-ordering of the reals at all,
  let alone one of length `ω₁`, because every projective set is Lebesgue
  measurable. **[known]**
- *Coding* versions of CH ("every real has a short name") turn out to be
  statements about Gödel's `L`, not about the size of the continuum. They
  can fail while CH holds (one Cohen real over `L`) and are refuted by
  large cardinals that leave CH open.

So CH's actual content lives in the part of the continuum that has no
names: arbitrary sets of reals and arbitrary functions between them. A
counterexample to CH, if there is one, is a set no one can define; a
witness to CH, if there is one, is a well-ordering of the reals that
(under large cardinals) is not projective.
**[view, summarising the theorems above]**

**The candidate headline, tested.** A tempting summary is: "CH is
definitely true for nameable sets, and conventional for arbitrary sets."
Half of this survives.

- *Survives:* simply definable sets of reals obey CH (the perfect set
  property: Borel and analytic sets in ZFC, projective sets under large
  cardinals; classical results, not this project's). And CH is the only value with a
  `Σ²₁` certificate (§3).
- *Does not survive as stated:* the project's own naming results do not
  support "CH is true for the nameable world". Compression is refuted by
  large cardinals independently of CH. Nameable Freiling darts favour the
  ¬CH intuition. Nameable ultrafilters fix part of Cichoń's diagram, not
  the continuum. The accurate statement is that the nameable world splits:
  CH-like for sets, ¬CH-like for functions and orderings.
- *"Conventional for arbitrary sets"* is fair as a description of what
  forcing allows (§2), but "conventional" is a view, not a theorem (§5).

## 5. What happens without a completed infinity

The note on the ladder without completed infinity asks which statements stay definite
under weaker views of what infinite totalities exist.

- If the natural numbers form a finished totality but sets of them are
  only "as built" (Weyl, Feferman), the first rung that stops being
  definite is the first quantifier over all sets of numbers. CH is far
  above that. **[paper; the stance is classical]**
- In Feferman's semi-intuitionistic theory with "the reals form a set",
  Rathjen proved that CH ∨ ¬CH is *not* provable (JSL 81, 2016). The
  power set of the reals is not a set there, which is exactly where CH
  lives. So CH is formally indefinite in Feferman's sense, while all of
  second-order arithmetic is definite. **[known]** (The project's reading
  of where the line falls is **[AI-refereed]**.)
- Nothing about numbers or computation, and nothing at the `Σ¹₂` level
  or below, can depend on CH, choice or Banach–Tarski. **[known]**

So under every stance weaker than "there is one intended universe of
sets", CH is indefinite. Under the one-universe stance (Gödel's, and
Woodin's), CH has a value that we do not yet know. **[view]**

## 6. Two notions of size

The two-notions-of-size note argues that CH is hard because Cantor's
notion of size (one-to-one matching) is imposed, and it is not the only
consistent notion. On the part–whole scale (numerosity, Benci–Di Nasso),
the analogue of CH is trivially false (§4 table). But the part–whole
scale does not answer Cantor's question; it replaces it with an easy one.
And it has real costs: it needs choice (every numerosity gives a set of
reals without the Baire property), it is not canonical (one notion per
ultrafilter, agreeing on very little), and in most universes no specific
numerosity can even be defined. **[paper, from known ingredients]**

What survives in every case is a question about **matching**: is there an
uncountable set of reals that cannot be matched one-to-one with all the
reals? That is Cantor's CH with the word "size" removed. **[view]**

## 6a. Which axioms CH really depends on

A natural conclusion from §§0a–6 is that the trouble comes from two axioms:
Power Set and Choice. That is roughly right, with three corrections.

**Power Set is where CH lives, but not one application of it.** Once ℕ is
a completed set (Infinity) and its subsets form a completed set `ℝ`
(Power Set, once), the reals are fixed enough for all of second-order
arithmetic to be definite: Rathjen's theory `T` has `ℝ` as a set and every
second-order sentence is definite there. CH escapes only because it
quantifies over arbitrary *subsets of `ℝ`*, and in `T` those do not form a
set. So the root is Power Set applied a second time, to `ℝ`, together with
classical logic for quantifiers over that collection. **[known: Rathjen
2016; project reading in the note on the ladder without completed infinity §§7, 9]**

**Choice is not the source of the independence.** CH is already
independent of ZF without Choice: forcing works over ZF, Gödel's `L`
satisfies CH (and in `L` the reals have a definable well-ordering, so no
choice principle is needed to produce a witness), and Cohen's model
satisfies ¬CH. **[known]**

**What Choice does is make the question one question.** Without Choice,
"CH" splits into inequivalent forms. In Solovay's model (ZF + dependent
choice, from an inaccessible) every uncountable set of reals has the size
of `ℝ`, so the "no intermediate size" form holds; but `ℝ` cannot be
well-ordered, so `2^ℵ₀ = ℵ₁` fails, and `ℵ₁` and `2^ℵ₀` are simply
incomparable. Choice well-orders `ℝ` and forces every cardinality to be
comparable, so all the forms coincide and "is `c = ℵ₁`?" becomes a single
question about where `c` sits in the ℵ list. Choice is also what supplies
the undefinable sets (non-measurable, no perfect subset) in which §4 found
CH's content. **[known]**

**Most mathematics does not use either at that height.** A large part of
analysis used in science can be carried out in systems far below full
Power Set and Choice: Feferman argued that "a little bit goes a long way",
in predicative systems conservative over Peano arithmetic, and reverse
mathematics finds many core theorems at or below `ACA₀`.
**[known; Feferman, *PSA 1992*; note "many", not "most"]** And §2 shows
that nothing about numbers depends on CH at all, and nothing simple about
sets of numbers.

**Reading.** CH is a question about what the axioms commit us to *above*
the reals: arbitrary collections of reals (Power Set again) arranged into
a single size scale (Choice). Those are exactly the parts of set theory
that are declared rather than built. **[view]**

## 7. Answer to the question

Putting §§2–6 together, in decreasing order of certainty.

1. **[known]** CH cannot be decided by ZFC, costs nothing to decide
   either way, and has no consequences for numbers or computation.
   CH itself proves nothing new about sets of natural numbers, and ¬CH
   nothing new there below `Σ¹₃`.
2. **[project theorems, mostly AI-refereed once]** Every value of the
   continuum other than `ℵ₁` that has been tested costs the same
   definability price as bare ¬CH; `ℵ₁` alone is cheap. Pricing picks
   out CH and only CH.
3. **[project theorems + known]** Every nameable version of CH has a
   definite answer, and the answers split: CH-like for definable sets,
   ¬CH-like for definable functions and orderings, and about `L` rather
   than the continuum for coding versions.
4. **[view]** CH's real content is about unnameable sets. Whether that
   content has a truth value depends on accepting one intended universe
   of sets. Without that, CH is indefinite (Rathjen's theorem makes this
   precise for one natural stance). With it, the best available evidence
   is two incompatible maximality and minimality principles, one favouring
   CH and one `ℵ₂`.

**This project's working view** leans to CH, as a claim about arbitrary
sets, being meaningless as a question with one true answer: the axioms
are chosen by people, and no reading of them is privileged. What is solid
is the mathematics around it, since every reading gives CH a value with
precise consequences.
The pricing results support this in one specific way. They show that CH
is special only under a smallness measure, and that the alternatives to
CH form a flat, featureless family in which no value is special. A
believer in a single universe can reject the view; nothing here refutes
that belief.

**What would change the picture.**

- A proof of Woodin's Ultimate L conjecture would strengthen the case
  that there is a canonical universe in which CH holds. **[open; known
  programme]**
- A proof of the compression conjecture (Question F in
  the compression note) would show that the only second-order way to
  get CH is "some real constructs all reals". **[open]**
- An independent check of the inputs that the `ℵ_{ω+n}` and `ℵ_{ω·2+1}`
  routes reuse from the earlier routes would firm up the flat price list
  past the first singular cardinal (the `ℵ_{ω+1}` route itself has now
  had two AI reviews). Whether it extends to every value of uncountable
  cofinality is **[open]**.

## 8. What is this project's and what is not

| result | ours? | status |
|---|---|---|
| CH and ¬CH tie on consistency | no | [known] |
| CH is projectively conservative; no effect on arithmetic | no | [known] |
| Perfect set property for projective sets under large cardinals | no | [known] |
| Woodin's Σ²₁ argument, (\*) gives `ℵ₂`, Ultimate L gives CH | no | [known] |
| Rathjen: CH indefinite in Feferman's theory | no | [known] |
| Symbol prices (535 / 538 / 1,235 / 1,218) | yes | [paper; script] |
| Definability prices: CH `Π¹₃` / `Σ²₁`, ¬CH `Π²₁` | the packaging is ours; the ingredients are known | [paper] |
| `Π²₁` routes to `c = ℵ₂, ℵ₃` at ZFC strength | yes (`ℵ₂`: coding by killing constructible stationary sets; `ℵ₃`: the Fischer–Friedman–Zdomskyy model reused) | [AI-refereed] |
| `Π²₁` routes to `c = ℵ_n`, every finite `n ≥ 4` | yes | [AI-refereed once] |
| `Π²₁` route to `c = ℵ_{ω+1}` | yes | [AI-refereed twice] |
| `Π²₁` routes to `c = ℵ_{ω+n}`, every finite `n ≥ 2` | yes | [AI-refereed once] |
| `Π²₁` route to `c = ℵ_{ω·2+1}` | yes | [candidate; AI-refereed once] |
| `Π²₁` routes to `c = ℵ_{α+1}`, every recursive `α ≥ 2` | yes | [candidate; AI-refereed once] |
| Lean: 591 theorems on the CH work (König, Sierpiński/Freiling, Gödel's V = L ⇒ CH, CH in 535 symbols, and more), no added axioms | the formalisations are ours; most results are known | [Lean] |
| Compression law, level 1 = constructible reals | yes | [paper] |
| Compression conjecture reduced to Question F | yes | reduction [AI-refereed], conjecture [open] |
| Freiling darts for nameable functions | yes | [paper]; Thm 29 [AI-refereed] |
| Nameable ultrafilter: left half of Cichoń `= ℵ₁` | numbers known (Schilhan); local witnesses ours | [known] / [AI-refereed] |
| Numerosity CH trivially false; numerosity needs non-Baire sets | yes, from known ingredients | [paper] |
| Two notions of size as a reading of CH | historical (Bolzano, Benci–Di Nasso, Mancosu, Parker) | [view] |

## 9. Where the detail is

Every working note behind this review is in [`proofs/`](proofs/), with
the referee reports and scripts; [`proofs/README.md`](proofs/README.md)
maps each section above to its notes and gives their status. The notes
named in words above are, in `proofs/`: the price-list note
`CH-PRICE-BOTH-SIDES.md`; the `ℵ_{ω+1}` route and Lemma M notes; the note
on axioms that decide CH `AXIOMS-THAT-DECIDE-CH.md`; the compression note
`CH-AS-COMPRESSION.md` with `QUESTION-F-FLATNESS.md`; the Freiling-darts
note `FREILING-DARTS-AS-NAMING.md`; the nameable-ultrafilter synthesis
`NAMEABLE-ULTRAFILTERS-SYNTHESIS.md` and the Cichoń note
`NAMEABLE-ULTRAFILTER-CICHON.md`; the numerosity note `NUMEROSITY-AND-CH.md`
and the two-notions-of-size note `TWO-NOTIONS-OF-SIZE-AND-CH.md`; the note
on the ladder without completed infinity
`LADDER-WITHOUT-COMPLETED-INFINITY.md`; and the background CH notes
`CONTINUUM-HYPOTHESIS-NOTES.md` and `CH-AND-NAMING.md`. Related public
notes:
[`../large-numbers/LARGE-CARDINALS-AND-THE-LADDER.md`](../large-numbers/LARGE-CARDINALS-AND-THE-LADDER.md)
and
[`../large-numbers/ASSUMPTION-COST-SCALE.md`](../large-numbers/ASSUMPTION-COST-SCALE.md).

## Sources

- K. Gödel, *The consistency of the continuum hypothesis* (1940); "What
  is Cantor's continuum problem?", *Amer. Math. Monthly* 54 (1947).
- P. Cohen, "The independence of the continuum hypothesis", *PNAS* 50
  (1963).
- W. B. Easton, "Powers of regular cardinals", *Ann. Math. Logic* 1
  (1970).
- W. H. Woodin, "The continuum hypothesis, I and II", *Notices AMS* 48
  (2001), Part I 567–576, Part II 681–690; and later work on Ultimate L.
- D. Asperó and R. Schindler, "Martin's Maximum⁺⁺ implies Woodin's axiom
  (\*)", *Annals of Math.* 193 (2021).
- P. Koellner, "The Continuum Hypothesis", *Stanford Encyclopedia of
  Philosophy*.
- M. Rathjen, "Indefiniteness in semi-intuitionistic set theories: on a
  conjecture of Feferman", *JSL* 81 (2016), arXiv 1405.4481.
- J. Schilhan, "Tree forcing and definable maximal independent sets in
  hypergraphs", *JSL* 87 (2022), arXiv 2009.06445.
- V. Fischer, S. D. Friedman and L. Zdomskyy, on projective well-orders
  with `c = ℵ₃` (as cited in the price-list note).
- C. Freiling, "Axioms of symmetry: throwing darts at the real number
  line", *JSL* 51 (1986).
- V. Benci and M. Di Nasso, "Numerosities of labelled sets", *Adv. Math.*
  173 (2003).
- P. Mancosu, *Review of Symbolic Logic* 2 (2009); M. Parker, *Review of
  Symbolic Logic* 6 (2013).
