"""Remark 3.3 check: with the 'cheap' threshold a_k/2 the d_k-a_k link of PR #85 fails.

Random W(c) subset of R (each point in with prob 1/2), d histories.
S = points lying in fewer than d/2 of the d sets. Every c is 'cheap at 1/2'
(|S cap W(c)| < |S|/2) although |S| is about |R|/2. With threshold 1/4 the
largest S cheap for all d sets is at most 4|L_C|, L_C = points in <= d/3 sets.
"""
import random
random.seed(1)
R = 200000
for d in (5, 9, 15, 25):
    W = [[random.random() < 0.5 for _ in range(R)] for _ in range(d)]
    deg = [sum(W[c][n] for c in range(d)) for n in range(R)]
    S = [n for n in range(R) if deg[n] < d / 2]
    worst = max(sum(W[c][n] for n in S) / len(S) for c in range(d))
    L = sum(1 for n in range(R) if deg[n] <= d / 3)
    print(f"d={d:2d}  |S|/|R|={len(S)/R:.3f}  max_c |S∩W(c)|/|S|={worst:.3f} (<0.5)  |L_C|/|R|={L/R:.4f}")
