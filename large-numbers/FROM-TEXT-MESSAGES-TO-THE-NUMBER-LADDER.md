# From text messages to the number ladder

What's the biggest number you can fit in a text message? After watching
[CodeParade's challenge](https://www.youtube.com/watch?v=Mzgw6zMtipQ)
and [the follow-up](https://www.youtube.com/watch?v=kQLcoSuMKHg),
I kept wondering how much of the answer was already sitting at the other
end of the phone.

## I can win in three symbols

Try **9 ✦ 9**. I could tell you that my star makes this bigger than
anything you've thought of. You'd be quite entitled to ask what the star
means. If I have to send a second message containing an enormous manual,
how much space did I really save?

A real example is more interesting. [At about 9:03 in the second
video](https://www.youtube.com/watch?v=kQLcoSuMKHg&t=543s), CodeParade
describes a Binary Lambda Calculus program that **exceeds** Loader's number
in 233 bytes. That's 93 bytes over the 140-byte challenge. Even if it
had fitted, you would still need to know how to read the program.

## What did we agree on in advance?

Call the rulebook **R**. It specifies an alphabet, which strings make sense
and what it means for a string to name a particular number. Give me at most
**n** symbols. The largest natural number I can name is **BN(R, n)**,
provided a record exists. With a fixed finite alphabet there are only
finitely many candidate strings. Our naming rules require a successful
description to pick out a single number.

A related question is how much space it takes to name one particular
number. A record greater than six needn't tell us how to write six. Finding *a* short description
gives an upper bound on that price. Proving that every shorter one fails
is another problem altogether.

[Formal setup and conventions](BN-function.md)

## Three places where binary comes in

**1. Encoding a message.** If we agree on sixteen different symbols, four
bits identify each one. A parenthesis gets a code like everything else.
The grammar tells us what it does. We pay for each occurrence in the
message and can share the grammar across messages.

**2. Describing the rulebook.** I tried using [Binary Lambda Calculus](https://tromp.github.io/cl/Binary_lambda_calculus.html)
as a common language for writing interpreters. Would spending more bits
on the interpreter predict how fast the record grows?

The [six-system comparison](KAPPA-TABLE.md) didn't give a simple answer.
Some entries are estimates. Others are sizes of particularly clever
programs that hit a milestone. A program that wins one race needn't be
able to interpret every entry in the competition. Even the choice of
which interpreter we all start with affects the bill.

A short universal interpreter can already run any computable procedure,
given a suitable program. And writing down what it *means* for a statement
to be true can be easy even when deciding its truth is beyond an algorithm.
These are good reasons to be cautious about predicting power from file size.

**3. Writing down a budget.** This is where a logarithm will appear.
First, let's see what we can do without changing languages at all.

## How hard is it to write six?

Use the convention that a natural number is the set of its predecessors.
Zero has no members. In the language of the experiment, the formula

    ∀a(¬(a∈x))

says exactly that about x. Count both pairs of parentheses and you get
ten symbols. One has a member, and every member is empty. That takes 30
symbols in this construction. For two, we describe zero and one and
exclude anything else. The repeated copies soon dominate the cost.

| Number | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Symbols | 10 | 30 | 128 | 403 | 1,228 | 3,703 | 11,128 |

Now take six steps from zero. At each step add the current set itself as a
member. Expanding the steps in the same formal language takes **388 symbols**.
That's 96.5% fewer. We changed the strategy and kept the rules fixed.
We have no claim that 388 is optimal.

- [Walk through the two formulas](RAYO-EXPLAINER.md) or inspect
  [enumeration](rayo-lean/Rayo/K6.lean) and [successors](rayo-lean/Rayo/K6Chain.lean).
- [Counts.lean](rayo-lean/Rayo/Counts.lean) checks the lengths and connects
  the counted expressions to the Lean formulas. Search for
  **phi6T_cost** and **phi6chainT_cost**. Different ways of printing
  existential quantifiers can change the first count.
- [Sat.lean](rayo-lean-zf/RayoZF/Sat.lean) checks what the seven
  enumeration formulas mean over Mathlib's sets, including the
  hereditarily finite sets. The successor-chain proof is in the original
  finite-tree model. Counting a formula and proving what it denotes
  are separate checks.

## Where Busy Beaver enters

Suppose I insist on a proof in a fixed theory that my formula picks out
exactly the integer I claim. The proof can be long. Here we charge for
the formula. How fast can the largest *provably* nameable integer grow?

The familiar Busy Beaver game asks how long a halting machine can run
with a given number of states. For the theorem we use a related game.
Number the programs. Among programs with code at most N that halt on
input zero, take the **largest output**. This is the function called BB
in [BusyBeaver.lean](rayo-lean-boolos/RayoBoolos/BusyBeaver.lean).

A short program that stops leaves a finite computation we can check.
In the other direction, a program can search through proofs until it
finds one certifying a name. These two ideas put the provable naming
record between two Busy Beaver bounds, with **different input sizes**.
The result applies to consistent, computably axiomatized theories extending
the weak arithmetic specified in the theorem.

[Read the argument and hypotheses](PROVABLE-NAMING-REPORT.md) or find
**busy_beaver_sandwich** in [HardWire.lean](rayo-lean-boolos/RayoBoolos/HardWire.lean).

## What if I can talk about your whole language?

Imagine you're allowed a googol symbols. If my language can express
which of your strings are valid definitions and which numbers they name,
I can ask for **one more than the largest number you can name within that
budget**. I need a fixed set of instructions and your allowance. I never
have to send your winning entry.

A googol has 333 binary digits. In [one formal numeral encoding](rayo-lean-boolos/RayoBoolos/Binary.lean)
we read the digits by doubling and occasionally adding one. Each additional
digit costs at most six symbols. That gives about **2,000 symbols for the
budget**, plus the fixed instructions. Double the allowance and its binary
representation needs just one more digit.

This is a bound on message length after granting extra expressive power.
It does not tell us how many bits that power costs to acquire. That's
why the logarithmic comparison can work even though the earlier search
for a rulebook price law was inconclusive.

## Why can't I use that trick against myself?

Suppose the description of my own record plus one fits within the very
budget it talks about. Then I've named a number larger than *every* number
I can name within that budget, including itself. Something has to give.

[NoTop.lean](rayo-lean/Rayo/NoTop.lean) proves the abstract obstruction
and a conditional result for a stronger scheme. One must still justify
that the stronger language can supply the short descriptions. The
[ladder, section 3](THE-LADDER.md#3-why-there-is-no-top) separates the
formal statements from the arguments for particular languages.

[Rayo's duel](https://web.mit.edu/arayo/www/bignums.html) is a memorable
example of talking about a language from outside it. His detailed definition
uses *fewer than* a googol symbols. My general budget convention above uses
*at most* n. Beyond Rayo, [the discussion of Fish number 7](ABOVE-RAYO.md)
is a paper argument. The video groups examples into tiers for storytelling.
The adjacent letters are not a list of machine-checked comparisons.

## Check the proofs

Start with [the build instructions](README.md#checking-the-lean).
The small counting project needs only Lean. The other projects have
pinned dependencies. For a theorem-by-theorem guide, see section 9 of
[the report](PROVABLE-NAMING-REPORT.md). Many mathematical ingredients
are classical. The report discusses prior work and what was formalized here.
