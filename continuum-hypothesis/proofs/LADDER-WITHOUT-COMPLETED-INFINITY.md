# Which rungs of the ladder survive without completed infinity?

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](README.md).

Written 2026-11-29, as a follow-up to `NUMEROSITY-AND-CH.md` (PR #56). The
question: if you do not accept completed infinite totalities (the
predicativism of Weyl and Feferman, or potential infinity in the sense of
Aristotle, Brouwer and Linnebo–Shapiro), which rungs of `THE-LADDER.md`
still name a definite number, where exactly is the cutoff, and which theory
certifies each surviving rung?

Tags as in the rest of the project: **[paper]** argued here and checked only
by its author, **[classical]** a known result cited from memory unless a
source is named, **[expected]** believed standard but neither proved here
nor checked against a source, **[open]**.

Companion checklist: `LADDER-WITHOUT-COMPLETED-INFINITY-CHECKLIST.md`.

## 0. In plain language

**Two different ways a number can fail to be known.** The note keeps them
apart throughout.

- **Unprovable but definite.** `BB(745)` is a specific number. Every one of
  the finitely many 745-state machines either halts or runs forever, and
  which one it does is a fact about a finite rule run step by step. No
  theory we use (ZFC included) can tell us the number, but there is a
  number. We may never know the answer, but nothing about it is lost.
- **Indefinite.** Rayo's number is finite *in every universe of sets*, but
  different universes give different finite numbers. §6 proves this for
  Rayo's actual number, `Rayo(10¹⁰⁰)`, not just for some cooked-up formula:
  the constructible universe `L` and any universe containing the real `0#`
  have the same natural numbers, the same Busy Beaver values and the same
  arithmetic truths, and different Rayo numbers. So if you do not accept one
  intended universe of sets, there is no fact of the matter about which
  number Rayo's number is. In that sense Rayo's number has no answer in
  the real world. The reason is sharper than undecidability; see the next
  point.

**Why undecidability alone is not the test.** A natural first rule is: if
a number depends on something undecidable, it has no real-world answer.
Rayo's number does depend on undecidable things. But Busy Beaver also
depends on undecidable things, and has an answer. Riebel's 745-state machine
halts if and only if ZFC is inconsistent, so ZFC cannot decide whether it
halts. If ZFC is consistent, the machine never halts: the undecidable
question has a definite answer, and the answer is "no". The right test is:
**does the answer change between the models that agree on everything you
treat as real?** For Busy Beaver it does not, because every such model has
the same natural numbers. For Rayo it does. That is the line between the two
bullets above.

**The cutoff depends on how much you give up, and there are three sharp
places it can fall.**

| what you accept as a finished totality | highest rungs that stay definite | first rung that wobbles | where proved |
|---|---|---|---|
| nothing infinite (strict finitism) | part of rung 0: not even exponentiation is a total function | inside rung 0 | §2 |
| ℕ only as a potential infinity, with intuitionistic logic | rung 0; Busy Beaver only in the weak form "it is absurd that `BB(n)` has no value" | rung 1, Busy Beaver | §3 |
| ℕ as finished, sets of numbers only as they are built (Weyl, Feferman) | all of arithmetic truth, and the halting problem iterated along any ordinal below `Γ₀` | the first rung that quantifies over all sets of numbers (`Π¹₁`) | §4 |
| ℕ, and the hyperarithmetic sets as the predicative sets (Kreisel) | all of the above, the `Π¹₁` rung, and full second-order truth about the hyperarithmetic sets | `Σ¹₂` | §5 |
| ℕ and "some" universe of sets, no single one | everything up to and including `Σ¹₂` | `Σ¹₃` (records proved to differ) | §6 |
| one intended universe of sets | everything, Rayo included, but its value is unprovable | none | §6 |

So the shape the steering session expected (Busy Beaver and arithmetic truth
survive; second-order wobbles from `Σ¹₃`; Rayo has no fixed value) is right
for someone who doubts only *which* universe of sets is meant. It is too
generous for a predicativist: for Weyl and Feferman the wobble starts at the
very first set quantifier, two whole rungs earlier.

**What the sceptic gets as theorems.** Nothing finite depends on the
exotic constructions. CH, the axiom of choice (and so Banach–Tarski),
and every large-cardinal axiom are conservative over ZF for statements
about whole numbers: none of them can change a Busy Beaver value, an
arithmetic truth, or any `Σ¹₂` fact (§7). CH is not definite in Feferman's
precise sense, by a theorem of Rathjen (§7). And Rayo's number does lack a
fixed value once you deny a single universe (§6).

**Where the maths says otherwise.**

1. Under predicative semantics Rayo's construction does not merely lose its
   value: it names nothing at all (`RAYO-R0-WELLDEFINEDNESS.md` §4). That is
   worse than "finite but unknown".
2. "Defined as finite" does not save Rayo: finite-in-each-universe is not
   the same as one finite number (§6).
3. The Hilbert-hotel shift `n ↦ n+1` is a primitive recursive function on
   ℕ. Any stance that keeps Busy Beaver definite keeps the shift. What can be
   rejected consistently is the *sizing principle* "a bijection means the
   same size", which is what the numerosity note does (§7).
4. Even a sceptic about the exotic constructions keeps some facts about
   them. The statement "ZFC + CH is consistent" is a definite fact about finite
   proofs, true if ZFC is, and it is the kind of statement every stance
   above strict finitism keeps (§7).

**Feferman's own formal test (§9, second pass).** In Feferman's
semi-intuitionistic set theories, quantifiers bounded by sets of the theory
give a sufficient test for definiteness. In `SCS`, where `ℕ` is a set and the
reals are not, every arithmetic rung is definite and a `Π¹₁` naming sentence
of constant size is not (Theorem 7, using (H)). In Rathjen's `T = SCS + "ℝ is a set"`, the system in which he
proved CH indefinite, *all* of second-order arithmetic is definite, and the
first indefinite naming sentence is the third-order one that mentions CH
(Theorem 6). So the conjecture of the first pass, that the line in `T` falls
at `Π¹₁`, was false: it falls there in `SCS`, not in `T`.

## 1. What "definite" and "certified" mean here

Fix a *stance*: a description of which totalities are treated as finished,
and a class of *legitimate interpretations*, the structures the stance
regards as equally good readings of the language. Fix a rung `R` with
naming relation "`φ` names `k`" and record function `BN_R`
(`THE-LADDER.md` §1).

- `R` is **definite** for the stance if every legitimate interpretation
  gives the same naming relation, hence the same record function.
- `R` is **record-definite** if the record function is the same in all of
  them even where the naming relation is not. (This weaker property turns
  out to matter: §5, §6.)
- A theory `T` **certifies** `R` if `T` proves that the record function of
  `R` exists as a total function (reading (F) of `ASSUMPTION-COST-SCALE.md`
  §1) and `T` is acceptable to the stance.
- `R` is **definite but unprovable** in `T` when it is definite and `T`
  does not prove the values (`BB` in ZFC, by `RayoBoolos/NoExactValue.lean`
  for provable naming).
- `R` is **empty** for the stance if under the stance's semantics the
  construction names no number at all.

For a stance that accepts ℕ with classical logic, the legitimate
interpretations always share the standard natural numbers, so every rung
that only quantifies over numbers is definite. The interesting question is
always which *sets* the interpretations are allowed to disagree about.

## 2. Strict finitism: the cut is inside rung 0

Nelson's predicative arithmetic (Nelson, *Predicative Arithmetic*, 1986)
accepts only what is interpretable in Robinson's `Q`: addition and
multiplication are total, exponentiation is not. **[classical]**

- Each *specific* value such as `10¹⁰⁰` is fine: it is a closed term, and
  `Q` proves any true closed equation.
- The *function* `n ↦ 2ⁿ` is not certified. So the strict finitist loses the
  fast-growing hierarchy from `f₂` on as total functions, and with them
  every rung of the ladder.

Most people accept that a definition such as Rayo's picks out some finite
number; the strict finitist does not. The view is listed only to show where the bottom cut sits.

## 3. Potential infinity of ℕ: logic decides, not ontology

**The mirroring theorem.** Linnebo and Shapiro ("Actual and potential
infinity", *Noûs* 53, 2019) give a modal formalisation of "ℕ can always be
extended, but is never complete". With classical logic (*liberal*
potentialism), every sentence of arithmetic has a modal translation, and the
translations prove exactly what PA proves: potential infinity with classical
logic is arithmetically the same as actual infinity. With the stricter
reading (*strict* potentialism, where a universal claim must be backed by a
uniform method), the natural logic is intuitionistic, and the arithmetic is
Heyting arithmetic `HA`. **[classical: Linnebo–Shapiro 2019, from memory]**

So "potential infinity" alone changes nothing on the ladder. All of §4 below
applies to the liberal potentialist. What changes things is giving up
excluded middle for statements about all numbers.

**Strict potentialism.**

- *Rung 0 survives* up to the strength of the constructive theory used.
  `HA` proves total exactly the functions PA does (below `f_{ε₀}`), and
  stronger constructive theories (intuitionistic inductive definitions,
  Martin-Löf type theory with W-types) reach far further. **[classical for
  HA; expected for the stronger theories]**
- *Busy Beaver is only "not-not" defined.* **Proposition 1.** For each `n`,
  `HA ⊢ ¬¬∃m (m = BB(n))`, but for all large enough `n`,
  `HA ⊬ ∃m (m = BB(n))`. **[paper, from classical facts]**

  *Proof.* PA proves `∃m (m = BB(n))` (`ASSUMPTION-COST-SCALE.md` §2, rung
  1), so its Gödel–Gentzen translation, which is `HA`-equivalent to
  `¬¬∃m (m = BB(n))` since "`m = BB(n)`" is a conjunction of a `Σ₁` and a
  `Π₁` formula, is provable in `HA`. For the second claim, `HA` has the
  existence property: if `HA ⊢ ∃m ψ(m)` then `HA ⊢ ψ(k)` for some numeral
  `k`. Then PA would prove `k = BB(n)`, hence decide, for every `n`-state
  machine, whether it halts. Take `n` large enough that some `n`-state
  machine halts iff PA is inconsistent; PA would prove `Con(PA)`. ∎

  Uniformly, `HA ⊬ ∀n ∃m (m = BB(n))` by Church's rule, since `BB` is not
  computable. **[classical]**

So the strict potentialist's cut falls between rung 0 and rung 1. But the
loss is of a different kind from Rayo's. There is no second legitimate
reading of ℕ in which `BB(n)` has another value: `¬∃m (m = BB(n))` is
refutable. The strict potentialist declines to *assert* the value, and
never finds two candidate values. Every higher rung inherits the same
"not-not" status, and nothing more.

## 4. Predicativism given ℕ (Weyl, Feferman–Schütte)

The stance: ℕ is a finished totality, classical logic applies to statements
about numbers. Sets of numbers are not a finished totality. A set is
accepted when it is defined without quantifying over a totality that
contains it, in stages, and an ordinal can be used to index stages only
once it has been proved well-ordered by means already accepted. Feferman
and Schütte showed that the ordinals so obtained are exactly those below
`Γ₀`. **[classical: Feferman, "Systems of predicative analysis", JSL 29
(1964); Schütte (1965)]**

Legitimate interpretations: `ω`-models (the true ℕ, some collection of sets
of numbers) closed under the predicatively justified operations. They need
not contain every set of numbers.

### 4.1 Rung 0

| scheme | totality certified predicatively? | value of each `f(n)` |
|---|---|---|
| towers, Graham, `f_α` for `α < ε₀` | yes, PA; also Feferman's `W` | definite, and provable in `Q` for each `n` (a true `Σ₁` sentence) |
| Goodstein, hydra, `f_α` for `ε₀ ≤ α < Γ₀` | yes, by predicative theories of ordinal above `α` (for example `ATR₀`, ordinal `Γ₀`, predicatively reducible by Friedman–McAloon–Simpson 1982) | definite, provable in `Q` |
| TREE, SCG, Bashicu matrices, Loader | no: `∀n TREE(n) exists` is not provable in `ATR₀`, and its strength is at least the small Veblen ordinal, above `Γ₀` | definite, and each value provable in `Q` |

**[classical]** The last row is already a case of "definite but unprovable":
"TREE is total" is a `Π₂` sentence about numbers, so the predicativist
regards it as definitely true or false, and cannot prove it. Its only known
proofs quantify over all sets of finite trees.

### 4.2 Rungs 1 to ω

Busy Beaver, each oracle Busy Beaver `BB^{(k)}`, and every bounded-truth
naming rung are definite: they quantify only over numbers.

- **Certified by:** `RCA₀ + "0^{(k+1)} exists"`, inside `ACA₀`, which is
  predicative. Feferman's `W` ("Weyl vindicated", 1988), which is
  conservative over PA and enough for most applied analysis, certifies each
  finite rung by its unbounded search operator. **[classical for ACA₀;
  expected for the details of W]**
- **Arithmetic truth naming (rung ω)** is certified by `ACA₀⁺` ("the
  `ω`-th jump exists"), ordinal `φ₂(ε₀)`, well inside `Γ₀`. `W`, being
  conservative over PA, proves each value's existence but I expect not the
  uniform function. **[classical for ACA₀⁺; expected for W]**

### 4.3 The transfinite arithmetic rungs, and the cutoff

For a computable well-ordering `a` let `H_a` be the halting problem
iterated along `a` (the `a`-th jump). Its Busy Beaver `BB^{H_a}` is the
*`a`-th rung* of the transfinite arithmetic ladder.

**Theorem 2 (the predicative cutoff).** **[paper, assembled from classical
facts]**

1. For every `α < Γ₀` and a natural notation `a` for it, the predicativist
   certifies the `a`-th rung: some theory in the Feferman–Schütte
   autonomous progression proves that `H_a` exists, and with it the record
   function `BB^{H_a}`.
2. These rungs strictly increase with `α` (up to linear rescaling, each
   beats the one before by the Berry step of `GENERAL-NAMING-THEOREM.md`),
   and every one of them is strictly below the `Π¹₁` rung, which beats all
   hyperarithmetic Busy Beavers (`SECOND-ORDER-RUNGS.md` Thm 3).
3. No rung at or above their limit is certified: every set the progression
   proves to exist is arithmetic in some `H_a` with `|a| < Γ₀`, so every
   certified record function is below `BB^{H_{a+ω}}` for such an `a`.

So the predicative ladder is a transfinite sequence of arithmetic rungs of
length `Γ₀`, sitting strictly between arithmetic truth (rung ω) and the
first second-order rung. *Proof sketch.* (1) is the definition of the
autonomous progression together with the theorem that it reaches every
`α < Γ₀`. (2) is the hyperarithmetic Busy Beaver hierarchy of
`SECOND-ORDER-RUNGS.md`. (3) is the standard fact that the progression has
an `ω`-model consisting of the sets arithmetic in `H_a`, `|a| < Γ₀`.
**[expected for (3); I have not checked it against Feferman 1964]** ∎

For `Γ₀ ≤ |a| < ω₁^CK`, the rung `BB^{H_a}` is still definite (once `a` is
in fact well-ordered, `H_a` is the unique set satisfying the jump recursion,
in every `ω`-model that contains it, by induction along `a`), but the
predicativist cannot certify it, because they cannot certify that `a` is a
well-ordering. These are "definite but unprovable" in the same sense as
TREE.

### 4.4 The `Π¹₁` rung wobbles

**Proposition 3.** The `Π¹₁` naming relation is not the same in all
predicatively legitimate interpretations. **[paper, from a classical
theorem]**

*Proof.* Harrison (1968) gives a computable linear ordering `≺_H` that is
not well-founded but has no hyperarithmetic descending sequence. Let `φ(x)`
say: `x = 1` and `≺_H` has no descending sequence. This is a `Π¹₁` formula,
and `≺_H` has a constant-size computable description. In the `ω`-model
`HYP` of the hyperarithmetic sets `φ` names 1; in any `ω`-model containing a
descending sequence (the full power set, or any `β`-model) it names
nothing. Its `Σ¹₁` companion "`x = 0` and `≺_H` has a descending sequence"
names nothing in `HYP` and 0 in the full power set. ∎

So at the first set quantifier, two predicatively acceptable readings
already disagree about what a formula names. Whether the `Π¹₁` *record*
also differs between such readings is **[open]**; §5 shows the record is at
least of the same growth class in `HYP` and in the full power set.

This is the precise sense in which scepticism about completed infinities,
applied as a predicativist would, removes more than the steering session's draft said: not "from `Σ¹₃`",
but from `Π¹₁`.

## 5. Liberal predicativism: Kreisel's hyperarithmetic sets

Kreisel ("La prédicativité", 1960) proposed that the predicatively
*definable* sets are exactly the hyperarithmetic ones, `HYP`, without
requiring each to be predicatively *proved* to exist. **[classical]** Take
the single interpretation `HYP` (the true ℕ, set quantifiers ranging over
`HYP`) and ask what naming in full second-order arithmetic does there.

**Theorem 4.** Let `N_HYP(n)` be the largest number named by a formula of
second-order arithmetic of size `≤ n`, with set quantifiers read over
`HYP`. Then, up to linear rescaling of the argument,

```
N_HYP  ≈  N_TA(O)      (arithmetic-truth naming with a predicate for Kleene's O)
```

and consequently

```
Π¹₁ rung  <  BB^O  <  N_HYP  <  BB^{O^(ω)}  <  Σ¹₂ rung,
```

each `<` strict by more than any computable rescaling.
**[paper, sketch from classical ingredients]**

*Proof sketch.*

- *`N_HYP` down to `N_TA(O)`.* The set of indices of hyperarithmetic sets is
  `Π¹₁`, hence computable from `O`, and membership `k ∈ X_e` is decidable from
  `O` uniformly in a valid index `e`. Replace each set quantifier by a number
  quantifier over valid indices and each atomic formula by its fixed
  `O`-translation. This is linear in size.
- *`N_TA(O)` down to `N_HYP`.* By the Spector–Gandy theorem, a set is `Π¹₁`
  iff it is `Σ¹₁` over `HYP` (`∃X ∈ HYP` followed by an arithmetic
  formula). **[classical: Spector 1960, Gandy 1960; Sacks, *Higher Recursion
  Theory*, ch. III]** So `O` has a fixed definition over `HYP`; substitute it
  for the predicate.
- *Placement.* `N_TA(O)` is the rung-ω construction relativised to `O`:
  by `GENERAL-NAMING-THEOREM.md` Theorem 8 relativised, it beats every
  `BB^{O^{(k)}}` and is beaten by `BB^{O^{(ω)}}`. The `Π¹₁` rung is
  computable from `O` (`SECOND-ORDER-RUNGS.md`), hence below `BB^O`.
  `O^{(ω)}` is `Δ¹₂` with a short definition, and the `Σ¹₂` rung is Busy
  Beaver over `Δ¹₂` oracles paying for the description, so it beats
  `BB^{O^{(ω)}}` (and its jump) with a constant overhead. ∎

**Reading.** If the predicative sets are Kreisel's, the predicativist keeps
the whole `Π¹₁` rung (genuine `Π¹₁` truth is definable over `HYP`), and goes
one arithmetic ladder beyond it. But never as far as `Σ¹₂`: the statement
"there is a set that is Kleene's `O`" is true in the full power set and
false in `HYP`, so the `Σ¹₂` naming relation differs between the two, by a
formula of constant size. **[paper]**

Caveat. Kreisel's reading is not one the predicativist can adopt from the
inside: "`e` is an index of a hyperarithmetic set" is itself `Π¹₁`, so the
collection `HYP` cannot be surveyed predicatively. Feferman's objection to
Kreisel was of exactly this kind. §4 is the stance that a predicativist can
run; §5 is the one an outsider can describe.

## 6. Universe-relativity: Σ¹₂ is fixed, Σ¹₃ and Rayo are not

Now accept ℕ and the full power set, but not a single intended universe of
sets: any model of ZFC with the true natural numbers counts as a legitimate
reading. (This is the "multiverse" stance, in the width direction.)

**Fixed through `Σ¹₂`.** The `Π¹₁` and `Σ¹₁` naming relations are the same
in every such universe (Mostowski absoluteness), and so are the `Σ¹₂` and
`Π¹₂` ones between a universe, its inner models and its forcing extensions
(Shoenfield absoluteness). So these rungs are definite for this stance,
whatever happens to CH. **[classical]** They are certified by `Π¹₁-CA₀` and
`Π¹₂-CA₀` respectively, which make the truth sets objects; the
hyperarithmetic-over-`O` rung of §5 is certified by `Π¹₁-CA₀` too, since the
hyperjump of `O` computes `O^{(ω)}`. **[expected]**

**Not fixed from `Σ¹₃`.** A universe containing `0#` beats every
second-order naming level of `L` at the `Σ¹₃` level
(`SECOND-ORDER-RECORDS-ACROSS-UNIVERSES.md` §2), so the second-order
*records*, not just the naming relations, differ between `L` and such a
universe. **[paper]** Third-order records differ even between `L` and a
universe with the same reals and CH on both sides
(`CH-AND-NAMING.md` Proposition 6). **[paper]**

Large cardinals change this only for forcing extensions: with a proper class
of Woodin cardinals the whole of second-order truth, so every second-order
record, is the same in all set-forcing extensions
(`LARGE-CARDINALS-AND-THE-LADDER.md`). **[classical]** That freezes the
records only for someone who already accepts the large cardinals as
definite, which is a lot more than the stances above accept, and it does not
touch inner models such as `L`.

### 6.1 Rayo's own number is universe-relative

**Theorem 5.** Suppose `0#` exists. Then there are constants `c, D` such that

```
Rayo^V( c + D·log₂(n+2) )  >  Rayo^L(n)      for every n,
```

and in particular `Rayo^V(10¹⁰⁰) > Rayo^L(10¹⁰⁰)`: Rayo's number in `V` is
strictly bigger than Rayo's number in `L`. **[paper, sketch; same method as
`SECOND-ORDER-RECORDS-ACROSS-UNIVERSES.md` §2]**

*Proof sketch.* In `V`, `0#` is the unique real satisfying a fixed
first-order property (a well-founded remarkable Ehrenfeucht–Mostowski
blueprint), so it has a definition of constant size. **[classical]** From
`0#` one computes the complete first-order theory of `L`, and with it
whether "`φ` names `m` in `L`" for any formula `φ` and number `m` (the
number `m` is definable in `L`, uniformly and computably in `m`). So the
function `n ↦ Rayo^L(n)` is defined over `V` by one fixed formula `ψ(n, x)`
of size `c₀`. Writing `n` in binary with the usual set-theoretic arithmetic,
the formula `∃k (k = n ∧ ψ(k, x))` has size at most `c + D·log₂(n+2)` and
names `Rayo^L(n)`. Since `Rayo` is defined as one more than the largest
number named, `Rayo^V(c + D·log₂(n+2)) ≥ Rayo^L(n) + 1`. For
`n = 10¹⁰⁰`, the left argument is about `c + 333·D`, far below `10¹⁰⁰` for
any realistic `c` (the definition of `0#` and the syntax machinery take
perhaps `10⁵` to `10⁷` primitive symbols, by comparison with the counts in
`CH-AND-NAMING.md`; **[expected]**), and `Rayo^V` is non-decreasing. ∎

**What the theorem shows.** `L` and `V` agree on all of arithmetic, so on
every Busy Beaver value and every rung up to `Σ¹₂`. They differ on Rayo's
number, and the difference comes from one set of natural numbers, `0#`,
whose existence is a `Σ¹₃` statement. So Rayo's number depends on exactly the
kind of question the predicativist and the potentialist decline to treat as
settled: whether a certain set of numbers exists. For anyone who does not
accept a single intended universe, there is no fact about which finite
number Rayo's number is.

**What it does not show.** It uses that `0#` is consistent (a consequence
of a measurable cardinal). I have not found a pair of universes proved in
ZFC alone to disagree on `Rayo(10¹⁰⁰)`; forcing over `L` with a weakly
homogeneous forcing cannot give one by this method, because the truth of the
extension is then definable from the ground's forcing relation but the
ground's truth is not definable in the extension (`CH-AND-NAMING.md` §3).
**[open]**

### 6.2 Rayo under predicative semantics: empty, not just indefinite

Rayo's definition of satisfaction quantifies over all classes ("the
intersection of all relations obeying Tarski's clauses"). Read
predicatively, with only the classes a predicative class theory provides
(NBG, which is conservative over ZFC), the true satisfaction class need not
be among them, the quantifier goes vacuous, and **no formula names any
number** (`RAYO-R0-WELLDEFINEDNESS.md` §4). **[paper]** So for the
predicativist Rayo's number is not a finite number of unknown or
universe-dependent size: the definition fails to define a number. "Rayo's
number is defined as finite, so it isn't lost" holds only given the strong
class theory that the predicativist rejects.

Above Rayo, everything inherits at least Rayo's status: parameter steps and
the fine ladder of truth steps are fixed once Rayo's truth is fixed
(`ABOVE-RAYO.md` §5), so they are indefinite exactly when Rayo is, and the
height steps add a further choice (which collections of sets exist).

## 7. CH, Banach–Tarski and the Hilbert hotel

**Nothing finite depends on them.** **[classical]**

- `ZFC + CH`, `ZFC + ¬CH` and `ZF + AC` are conservative over `ZF` for
  arithmetic sentences, by Gödel's `L` and Cohen's forcing: neither CH nor
  choice can change an arithmetic truth. So no Busy Beaver value, no rung up
  to ω, and indeed no `Σ¹₂` fact can depend on CH or on choice (forcing CH
  either way does not change `Σ¹₂` truth, by Shoenfield).
- Banach–Tarski needs a non-measurable set. Without choice, it is
  consistent (relative to an inaccessible) that every set of reals is
  Lebesgue measurable (Solovay), and no arithmetic statement changes.
- CH is not definite in Feferman's formal sense. Feferman's
  semi-intuitionistic set theory `SCS` has intuitionistic logic in general,
  excluded middle for formulas whose quantifiers are all bounded by sets,
  Markov's principle for such formulas, and choice over sets. Feferman
  conjectured that `T := SCS + "ℝ is a set"` does not prove `CH ∨ ¬CH`, and
  Rathjen proved it ("Indefiniteness in semi-intuitionistic set theories:
  on a conjecture of Feferman", JSL 81, 2016; arXiv 1405.4481). The power
  set of `ℝ` is not a set in `T`, which is why CH escapes. **[classical;
  axioms checked against the arXiv version, 2026-11-29]** (The first pass of
  this note described the system wrongly, as treating quantifiers over
  subsets of `ℕ` as indefinite; in `T` they are bounded by the set `ℝ`, so
  they are definite. See §9.)

So "the world still functions without them" is a theorem: nothing about numbers or
computations, and nothing on the ladder below `Σ¹₃`, can depend on CH,
choice or Banach–Tarski.

**But "meaningless" and "can't exist" are stronger than the theorems.**

- CH is *indefinite*, which means its truth value varies between legitimate
  readings. Each reading still assigns it a value, and in each reading
  formulas that mention it name definite numbers (`x = 1` if CH, `0`
  otherwise: 1,147 symbols, `CH-AND-NAMING.md`). An indefinite question is
  not a nonsensical string.
- The theory of the exotic objects has definite finite content. "No proof
  of `0 = 1` from ZFC + CH exists" is a `Π₁` sentence: as definite as
  `BB(n)`, and true if ZFC is consistent. Even someone who thinks
  non-measurable sets "can't exist" is committed, by accepting ℕ, to
  definite facts about what follows from assuming them.
- **The Hilbert hotel.** The shift `n ↦ n + 1` is the successor function. A
  stance that keeps ℕ, and so keeps Busy Beaver definite, keeps the shift
  as a total injective function from ℕ onto ℕ minus 0. What can be
  consistently rejected is the step from "there is a bijection" to "same
  size". The numerosity theories of Benci and Di Nasso do exactly that, at
  the price of the properties priced in `NUMEROSITY-AND-CH.md`. So: the
  shift exists; whether it shows "the same number of guests" is a choice of
  size notion.

## 8. The ladder with the stances marked

Key: **C** definite and certified by the theory named; **D** definite, not
certified by the stance; **¬¬** only "not-not" defined; **I** naming
relation differs between legitimate readings (proved); **I_r** the record
function itself differs (proved); **∅** names nothing; **–** not even
total.

| rung | strict finitism (§2) | strict potentialism (§3) | Feferman–Schütte (§4) | Kreisel `HYP` (§5) | many universes (§6) | one universe |
|---|---|---|---|---|---|---|
| `f_α`, `α < ε₀` (towers, Graham) | – from `f₂` | C: `HA` | C: PA, `W` | C | C | C |
| `f_α`, `ε₀ ≤ α < Γ₀` (Goodstein) | – | C: constructive theories above `HA` | C: `ATR₀`, autonomous progression | C | C | C |
| TREE, BMS, Loader | – | D [expected: stronger constructive theories certify TREE] | D: totality not predicatively provable | D | C: `Π¹₁-CA₀` for TREE; Loader beyond `Z₂` | C |
| BB, rung 1 | – | ¬¬ (Prop 1) | C: `IΣ₁` pointwise, `ACA₀`, `W` | C | C | C |
| rungs `k`, bounded truth | – | ¬¬ | C: `ACA₀`, `W` | C | C | C |
| rung ω, arithmetic truth | – | ¬¬ | C: `ACA₀⁺` | C | C | C |
| `BB^{H_a}`, `|a| < Γ₀` | – | ¬¬ | C: autonomous progression (Thm 2) | C | C: `ATR₀` | C |
| `BB^{H_a}`, `Γ₀ ≤ |a| < ω₁^CK` | – | ¬¬ | D | C | C: `ATR₀` | C |
| `Π¹₁` / `Σ¹₁` naming | – | not addressed | **I** (Prop 3) | C: definable over `HYP` | C: `Π¹₁-CA₀` | C |
| `BB^O`, `N_HYP` | – | not addressed | I | C: `N_HYP` exact here (Thm 4) | C: `Π¹₁-CA₀` | C |
| `Σ¹₂` / `Π¹₂` naming, ITTM BB | – | not addressed | I | **I** (§5) | C: `Π¹₂-CA₀`, Shoenfield | C |
| `Σ¹₃` and up | – | not addressed | I | I | **I_r** (0# vs `L`) | C: `Z₂` plus a truth class; values unprovable |
| third order, CH-dependent names | – | not addressed | I (CH not definite: Rathjen) | I | I_r (`CH-AND-NAMING` Prop 6) | C, values unprovable |
| Rayo | – | not addressed | **∅** (§6.2) | ∅ | **I_r** (Thm 5) | C: MK or `ETR_ω` over GBC; values unprovable |
| above Rayo | – | not addressed | ∅ | ∅ | I_r | C or I (height steps need a further choice) |

Three cutoffs, each sharp:

1. **Strict potentialism** keeps rung 0 and loses assertibility at Busy
   Beaver (Prop 1), without ever finding two values.
2. **Predicativism (Feferman–Schütte)** keeps every arithmetic rung, through
   the `Γ₀`-th transfinite jump (Thm 2), and loses definiteness at the first
   set quantifier (Prop 3). Kreisel's reading moves the line up to just
   below `Σ¹₂` (Thm 4).
3. **Universe-pluralism** keeps through `Σ¹₂` and loses the *records*, not
   only the naming relations, at `Σ¹₃` and at Rayo (Thm 5).

And one divide that runs across all of them: from rung 1 to the top of the
column where a rung is still marked C or D, the values are definite and
almost all unprovable. Unprovability starts at Busy Beaver and never stops,
for every stance. Indefiniteness starts wherever the stance stops accepting
a totality.

## 9. Feferman's own cutoff: `SCS` and Rathjen's `T`

*Second pass, 2026-11-29.* The first pass ended with Conjecture A: in
Feferman's formal theory of definiteness, the line falls at the `Π¹₁` rung.
Reading Rathjen's paper (arXiv 1405.4481) settles it, with a correction.

**The systems.** **[classical, from the paper]**

- `IKP`: intuitionistic Kripke–Platek set theory (extensionality, pair,
  union, infinity, bounded separation, bounded collection, set induction
  for all formulas). No power set.
- `SCS := IKP + Δ₀-LEM + MP + BOS + AC_Set`: excluded middle and Markov's
  principle (`¬¬∃x φ → ∃x φ`) for bounded (`Δ₀`) formulas, bounded
  omniscience, and choice functions on sets for arbitrary formulas. Feferman's negative
  interpretation relates `SCS` to classical `KP`, whose proof-theoretic
  ordinal is Bachmann–Howard. The transfer of jump existence in Theorem 7
  uses a `KP` proof for the chosen presentation.
- `T := SCS + "ℝ is a set"` (equivalently, `P(ℕ)` is a set). Every theorem
  of classical second-order arithmetic is a theorem of `T` (Rathjen,
  Remark 2.5).
- Definite in a theory `S` means `S ⊢ θ ∨ ¬θ`.
- Rathjen's method: realizability over `L[A]` by indices of partial
  `Σ₁^{L[A]}` functions; a proof `D` of `θ` yields one hereditarily finite
  realizer `e_D` that works for every `A` (his Theorem 5.2). A realizer of
  a disjunction carries a tag saying which side holds, and a `Σ₁`
  computation that gives a tag in a smaller universe gives the same tag in
  a larger one. He builds two universes with the same reals, CH false in
  the first and true in the second, whose realizers would have to carry
  different tags.

**Theorem 6 (the line in `T` is at third order).** **[paper; immediate from
the axioms and Rathjen's theorem]**

1. Every sentence of second-order arithmetic is definite in `T`. Hence
   every naming sentence "`φ` names `k`" of every second-order rung
   (`Π¹₁`, `Σ¹₂`, `Σ¹₃`, …, full second-order truth) is definite in `T`.
2. The third-order naming sentence "`χ` names 1", where
   `χ(x) := (x = 1 ∧ CH) ∨ (x = 0 ∧ ¬CH)` (1,147 symbols in Rayo's language,
   `CH-AND-NAMING.md`), is not definite in `T`. The same sentence read as a
   Rayo naming sentence is a Rayo formula, so Rayo's naming relation is not
   definite in `T` either.

*Proof.* (1) In `T` the quantifiers `∀X ⊆ ℕ` and `∃X ⊆ ℕ` are bounded by
the set `ℝ`, and number quantifiers by `ω`, so every second-order sentence
is `T`-equivalent to a `Δ₀` formula in the parameters `ω, ℝ`, and `Δ₀-LEM`
applies. (Or: classical second-order arithmetic proves `θ ∨ ¬θ`, and its
theorems are `T`'s.) (2) Intuitionistically, `χ(1) ↔ CH` (as `1 ≠ 0` is
decidable), and under `CH` the formula holds only at 1. Hence
`T ⊢ ("χ names 1") ↔ CH`. A proof of `"χ names 1" ∨ ¬"χ names 1"` would
give `CH ∨ ¬CH`, against Rathjen. ∎

So the first pass got this wrong: in `T` the reals are a definite totality,
and the whole second-order ladder, `Σ¹₃` included, is definite, although
§6 shows `Σ¹₃` records differ between universes. Feferman's formal notion
and the "same in every universe" notion of §6 come apart here. `T` asks
only whether the quantifiers are bounded by a set it has. It does not ask
whether that set is the same in every universe.

**Theorem 7 (the line in `SCS` is at `Π¹₁`).** **[paper; conditional on
hypothesis (H) below]**

1. Every arithmetic naming sentence is definite in `SCS`: rungs 0 to ω.
   For each fixed arithmetic presentation `a` for which `KP` proves
   existence of the coded jump hierarchy `H_a` as a `Σ₁` theorem, `SCS`
   also proves that the hierarchy exists. With a supplied hierarchy, the
   `BB^{H_a}` naming sentences are definite with that hierarchy as a
   parameter. An assertion that uses the hierarchy without supplying it as
   a parameter is definite if `SCS` also proves uniqueness of the hierarchy.
2. Let `≺_H` be Harrison's computable ordering (ill-founded, with no
   hyperarithmetic descending sequence) and `P := "there is a descending
   sequence in ≺_H"` (a `Σ¹₁` sentence of constant size). Let
   `φ(x) := (x = 1 ∧ ¬P)`, a `Π¹₁` formula. Then "`φ` names 1" is not
   definite in `SCS`.

*Proof.* (1) In `SCS` the set `ω` is available, so an arithmetic sentence
is `Δ₀` in `ω` and `Δ₀-LEM` applies. For a specified arithmetic order,
a set of pairs of naturals codes the hierarchy. Its initial column,
successor jumps and limit joins are checked arithmetically in the code and
order. Package `ω`, characterized by the bounded condition that it is the
first nonzero limit ordinal, and any auxiliary coding witnesses with the
hierarchy. Existence then has the form `∃H δ(H)` for bounded `δ`.

If `KP` proves that existence statement for the specified presentation,
Feferman's negative interpretation (Theorem 5(I)) gives
`¬¬∃H δ(H)` in `SCS`. The bounded matrix is equivalent to its negative
translation by `Δ₀-LEM`, and Markov's principle removes the double negation.
With `H` supplied, the oracle naming assertion is bounded in `H, ω`. If
`SCS` proves uniqueness of the hierarchy, choose its existential witness
and decide the bounded naming assertion about it. In the negative case
uniqueness excludes any hierarchy witnessing the positive assertion. This
gives excluded middle also for the sentence that specifies the hierarchy
by its defining property.

An external bound on the order type alone supplies no `KP` proof for a
particular arithmetic presentation. To assert exact coverage for a
notation system, one would need to specify the system and verify the
required recursion proofs for its presentations.

(2) Intuitionistically "`φ` names 1" `↔ ¬P`, so definiteness would be
`SCS ⊢ ¬P ∨ ¬¬P`. Suppose it holds with derivation `D`, and let `e_D` be its
realizer. In this realizability a negation `¬ψ` is realized (by anything)
exactly when `ψ` has no realizer, and `∃x δ(x)`, with `δ` bounded, is
realized exactly when some `x` in the universe satisfies `δ`.

- Interpret in `L_{ω₁^CK}`. Its reals are the hyperarithmetic ones, so there
  is no descending sequence through `≺_H`. So `P` has no realizer, `¬P` is
  realized, `¬¬P` is not, and the tag computed by `e_D` is "left".
- Interpret in `L_{ω₂^CK}` (the next admissible). It contains `O`, and from
  `O` one picks a descending sequence greedily inside the ill-founded part of
  `≺_H`. So `P` is realized, `¬P` is not, and the tag must be "right".
- The tag is the output of one `Σ₁` computation with the same inputs. A
  `Σ₁` computation that halts in `L_{ω₁^CK}` halts with the same output in
  the larger `L_{ω₂^CK}`. Contradiction. ∎

**Hypothesis (H).** The realizability theorem for `SCS` (Rathjen's
Theorem 5.2 without the parameter `ℝ`) holds with the realizability
interpreted in any admissible `L_α`, with partial `Σ₁^{L_α}` functions as
realizers and the same realizer `e_D` for every `α`; and bounded formulas
are realized exactly when they are true. I checked the axioms one by one in
outline. Bounded collection, strong collection and `AC_Set` need
`Σ₁`-collection, which admissibility gives. Set induction needs the
`Σ₁`-recursion theorem, which holds in admissible sets. `Δ₀-LEM` needs
`Δ₀` truth to be `Δ₁`, and `MP` needs unbounded `Σ₁` search. Nothing uses
power set or any universe beyond an admissible one. This matches
Feferman's statement that `SCS` has `KP` strength by Tharp-style
realizability. I have not checked it against Tharp's or Rathjen's full
proof. **[expected]**

**Reading.** Bounding the quantifiers by sets of the theory establishes
definiteness for the lower rungs here. Theorems 6 and 7 give specific
indefinite naming sentences at the higher rungs.

| what the theory makes a set | definite rungs | first indefinite naming sentence | source |
|---|---|---|---|
| `ω` (`SCS`) | rungs 0 to ω; `BB^{H_a}` with a supplied hierarchy, whose existence transfers for presentations with the specified `KP` proof | `Π¹₁`, via the Harrison ordering (constant size) | Thm 7, given (H) for the indefinite example |
| `ω` and `ℝ` (`T`) | all of second-order arithmetic | third order: the CH formula, 1,147 symbols | Thm 6, from Rathjen |
| `ω` and `ℝ` (`T`), in Rayo's language | the bounded lower rungs above | the same CH-dependent naming sentence read in Rayo's language | Thm 6(2) |

`SCS` puts the line where §4 put the Feferman–Schütte predicativist
(Prop 3), and for the same reason: the indefiniteness proof of Theorem 7
compares the hyperarithmetic universe with a larger one, exactly as
Prop 3 does. The comparison of Bachmann–Howard with `Γ₀` concerns
proof-theoretic ordinals. For the definite jump rungs, the theorem uses
the presentation-specific recursion proofs described above. `T` puts
the line at third order, where CH supplies the indefinite example, also
expressible in Rayo's language.

**Next attack.** The record, not the relation. Theorem 6 shows the
third-order naming *relation* is indefinite in `T`. Is some sentence
"`N₃(n) = m`" (the third-order record at a fixed size) indefinite in `T`?
Rathjen's two universes have the same reals with CH flipped, which is
exactly the setting of the open question in `CH-AND-NAMING.md` §3a, "does
a record change *because* CH flipped?". His realizer argument turns any
difference in records between `L[C]` and `L[C ∪ E]` that his uniform tag
cannot follow into indefiniteness. So the two questions are now one. The
first step is to compute `N₃` in his two universes, using the forcing
translation of `CH-AND-NAMING.md` §3.

A second, independent attack: find a pair of models of ZFC, with no extra
consistency assumption, that disagree on `Rayo(10¹⁰⁰)` (closing the gap
left by Theorem 5's use of `0#`). Candidate: `L` against `L[c]` for a
*non-homogeneous* forcing that adds a real coding a small piece of `L`'s
truth, where the homogeneity obstruction of §6.1 does not apply.

## 10. Status

Second pass (2026-11-29): §9 replaces Conjecture A with Theorems 6 and 7.
Theorem 6 is immediate from Rathjen's paper. Theorem 7 depends on
hypothesis (H) for the Harrison example. §7's description of Feferman's
system is corrected.

The [J6 review](reviews/reports/J6-PR58-feferman-line.md) checked (H) using
Rathjen's finite-level application and checked both indefinite examples.
The iterated-jump discussion now gives the transfer for presentations
with a `KP` existence proof. Exact coverage for a chosen notation system
remains open in this note.

All of §§3–6 is paper only, checked by its author on one pass. The new
statements are Proposition 1 (an easy assembly), Theorem 2 (an assembly,
with item 3 unchecked against the source), Proposition 3 (immediate from
Harrison), Theorem 4 (the most substantial; the two linear translations are
sketched, not written out) and Theorem 5 (the `0#` argument applied to
Rayo's own function). None has been checked against the literature for
priority. The philosophical readings of the stances (§§3–5) are mine and
are contestable; in particular Weaver ("Predicativity beyond `Γ₀`", 2005)
argues that the predicative limit lies above `Γ₀`, which would move the
Feferman–Schütte column of rung 0 and Thm 2 upward without changing
Prop 3.

## Sources

- S. Feferman, "Systems of predicative analysis", *JSL* 29 (1964); "Weyl
  vindicated: *Das Kontinuum* seventy years later" (1988); "Is the
  Continuum Hypothesis a definite mathematical problem?" (EFI project,
  2011). From memory.
- K. Schütte, "Eine Grenze für die Beweisbarkeit der transfiniten
  Induktion in der verzweigten Typenlogik" (1965). From memory.
- H. Friedman, K. McAloon, S. Simpson, "A finite combinatorial principle
  which is equivalent to the 1-consistency of predicative analysis" (1982).
  From memory.
- G. Kreisel, "La prédicativité", *Bull. Soc. Math. France* 88 (1960).
  From memory.
- J. Harrison, "Recursive pseudo-well-orderings", *Trans. AMS* 131 (1968).
- C. Spector, "Hyperarithmetical quantifiers" (1960); R. Gandy, "Proof of
  Mostowski's conjecture" (1960); G. Sacks, *Higher Recursion Theory*
  (1990).
- Ø. Linnebo and S. Shapiro, "Actual and potential infinity", *Noûs* 53
  (2019). From memory.
- M. Rathjen, "Indefiniteness in semi-intuitionistic set theories: on a
  conjecture of Feferman", *JSL* 81 (2016), arXiv 1405.4481. Read for the
  second pass: Definitions 2.1 and 2.4, Remark 2.5, Theorem 5.2 and §6.
- S. Feferman, [On the strength of some semi-constructive
  theories](https://math.stanford.edu/~feferman/papers/SemiConstr.pdf),
  Theorem 5(I), as checked in the J6 review.
- W. Tharp, "A quasi-intuitionistic set theory", *JSL* 36 (1971). Not
  read.
- E. Nelson, *Predicative Arithmetic* (1986).
- N. Weaver, "Predicativity beyond `Γ₀`" (2005, arXiv preprint). From
  memory.
- J. Riebel, the 745-state ZFC-independent Turing machine (2023), building
  on Aaronson–Yedidia (2016) and O'Rear. From memory.
- S. Simpson, *Subsystems of Second Order Arithmetic* (2nd ed., 2009).
