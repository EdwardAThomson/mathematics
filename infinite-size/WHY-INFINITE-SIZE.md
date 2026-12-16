# Why infinite size needs more than one comparison

Start with the positive integers. Write the even numbers underneath them in order. The number under 17 is 34. Every number above has a partner below and every number below has one above. In Cantor’s sense the rows have equal size.

Now draw a line after 100 on **both** rows, using the values of the numbers. There are 100 entries above and 50 below. The partner of 51 is on the other side of the line. Moving the line to a million leaves the same fraction of partners beyond it.

The pairing asks whether everyone can have a partner. The moving line asks how often we encounter an even number. We can answer both questions without having to pick a favourite.

## The missing 2

Cross out 2. A new pairing sends each positive integer to twice its successor. And in the long run the frequency of the remaining evens is still one half.

| Cutoff | Evens | Evens without 2 | Difference in shares |
|---:|---:|---:|---:|
| 10 | 5 | 4 | 1/10 |
| 100 | 50 | 49 | 1/100 |
| 1,000,000 | 500,000 | 499,999 | 1/1,000,000 |

The gap in counts is always one. The gap in shares tends to zero. If we want every proper part to be smaller, we can keep track of the count before taking the limit. The price is immediate. We must give up the rule that every pairing preserves size.

## Which side is ahead?

Compare the evens with the odds. At every even cutoff they tie. At every odd cutoff the odds lead by one. If we use only initial segments, the evens can never win. But a sample can contain the first 100 numbers and also 102. Now the evens lead 51 to 50. The same trick works beyond every even cutoff.

Adding one extra number to a very large sample barely affects the share of **any** set. Even a complete table of limiting shares can therefore miss a change in the winner. This raises a stronger question. If someone hands us a probability for every set of integers, can we tell which exact comparisons are unavoidable?

Suppose the probability is finitely additive and gives each individual number probability zero. The [comparison theorem](PAPER.md) gives a practical test. If the probabilities differ, the larger probability wins. For a tie, cross out the elements the two sets share. If only finitely many remain on one side, those can be compared directly with what remains on the other. If both sides have infinitely many left, either can win under the sampling rules of the theorem.

The last qualification matters. Requiring every sample to be an initial segment would already rule out our 102 example. The [companion paper](PREFIX-PAPER.md) asks how much of that restriction can be recovered by asking for symmetry instead.
