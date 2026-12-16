# The continuum hypothesis, Part II

**Status.** The pricing arguments are on paper. “Refereed” means reviewed by AI. No human referee has checked these results, and Lean verification covers only the [listed steps](lean/LEAN-COVERAGE.md).

## How far does the price list go?

Suppose someone showed you how to get exactly ℵ₁₇ real numbers in a model of set theory. You might still ask how much of the answer they put into the instructions. Did they simply demand ℵ₁₇? Could a rule about sets of reals pick out that value on its own?

That distinction motivates the [price list](DOES-CH-HAVE-AN-ANSWER.md). Here the price measures the logical form of a rule. It does not count the pages in its proof. A short instruction may take a long forcing argument to justify.

Take ℵ₂ and ℵ₁₇. The two targets are incompatible. What the paper arguments offer is a different rule for each target, with the same bound on logical complexity. Neither rule tells us which model we inhabit.

There is a striking interruption. You can aim higher and higher through the finite indices, but you cannot have exactly ℵ_ω reals. And yet the next cardinal, ℵ_{ω+1}, is back on the price list. The obstruction applies to the limit itself. It leaves room for its successors.

[The technical note](PART-II-ROUTES.md) explains the obstruction and the first step beyond it. It also separates a claim about each fixed finite distance from a claim about reaching a limit.

## Two meanings of size

All these targets use Cantor’s comparison by pairing. Change the comparison and the original question can change with it.

The [measure version of CH](README.md#:~:text=Other%20rulers) asks whether every set of reals of cardinality less than the continuum has length zero. CH implies this, but in models where CH fails, the measure statement can be either true or false.

Numerosity starts from a different rule. If every proper inclusion strictly increases size, take a countably infinite subset of the reals and add one real outside it. The new set sits strictly between the original subset and the whole line under that rule. Under pairing, it is still countable.

[The Axioms of Infinite Size](../infinite-size/README.md) compares the questions that pairing, length and part–whole counting let us ask.
