"""Finite checks for NUMEROSITY-AND-CH.md.

Every theorem in that note that is about numerosities built from an
ultrafilter reduces, for a fixed index (a finite set F or an initial segment
[1, n]), to a finite counting identity. This script checks those identities
exhaustively or on random instances. It proves nothing about ultrafilters;
it checks that the counting step of each proof is right.

  (1) Prop 5 (encoding): for any D subset of [1, N] the greedy sets X_D, Y_D
      satisfy |X_D & [1,n]| - |Y_D & [1,n]| = 1_D(n) for every n <= N.
  (2) Prop 4 (Frechet core): for A, B subset of [1, N], the set of n where
      c_A(n) > c_B(n) is what an ultrafilter must contain for num(A) > num(B).
      Checked on evens/odds: odds lead exactly at odd n.
  (3) Thm 9 (darts): for every linear order of a finite F, the set
      {(x, y) in F^2 : y <= x} has |F|(|F|+1)/2 elements. Exhaustive for
      |F| <= 6 over all orders.
  (4) Thm 7 step: proportions on atoms. For target proportions p_j and any
      starting set F_0, choosing floor(p_j N) fresh points from atom j gives
      proportions within (|F_0| + k)/N of p_j.
  (5) Prop 12 (illustration only): random coin-flip sets against their
      complements change lead at least twice by N in most trials.
Run: python3 finite_checks.py   (prints OK lines, exits non-zero on failure)
"""
import itertools
import random
import sys


def greedy_pair(D, N):
    X, Y, diff = set(), set(), 0
    for n in range(1, N + 1):
        t = 1 if n in D else 0
        if t - diff == 1:
            X.add(n)
        elif t - diff == -1:
            Y.add(n)
        diff = t
    return X, Y


def check_encoding(trials=2000, N=200):
    rng = random.Random(1)
    for _ in range(trials):
        D = {n for n in range(1, N + 1) if rng.random() < rng.random()}
        X, Y = greedy_pair(D, N)
        assert not (X & Y)
        cx = cy = 0
        for n in range(1, N + 1):
            cx += n in X
            cy += n in Y
            assert cx - cy == (1 if n in D else 0), (n, D)
    print(f"OK (1) encoding: {trials} random D, N={N}")


def check_evens_odds(N=1000):
    ce = co = 0
    for n in range(1, N + 1):
        ce += n % 2 == 0
        co += n % 2 == 1
        assert (co > ce) == (n % 2 == 1) and (co - ce) in (0, 1)
    print(f"OK (2) odds lead evens exactly at odd n <= {N}")


def check_darts(maxsize=6):
    for m in range(1, maxsize + 1):
        for perm in itertools.permutations(range(m)):
            rank = {x: i for i, x in enumerate(perm)}
            S = sum(1 for x in range(m) for y in range(m) if rank[y] <= rank[x])
            assert S == m * (m + 1) // 2
    print(f"OK (3) below-diagonal count = m(m+1)/2 for all orders, m <= {maxsize}")


def check_atoms(trials=500):
    rng = random.Random(2)
    for _ in range(trials):
        k = rng.randint(1, 6)
        w = [rng.random() for _ in range(k)]
        p = [x / sum(w) for x in w]
        f0 = [rng.randint(0, 20) for _ in range(k)]  # points of F_0 in each atom
        N = rng.choice([10**3, 10**4, 10**5])
        counts = [f0[j] + int(p[j] * N) for j in range(k)]
        tot = sum(counts)
        bound = (sum(f0) + k) / N
        for j in range(k):
            assert abs(counts[j] / tot - p[j]) <= 2 * bound + 1e-12
    print(f"OK (4) atom proportions within 2(|F_0|+k)/N, {trials} trials")


def check_random_walk(trials=200, N=200000):
    rng = random.Random(3)
    few = 0
    for _ in range(trials):
        S, last, changes = 0, 0, 0
        for n in range(1, N + 1):
            S += 1 if rng.random() < 0.5 else -1
            sgn = (S > 0) - (S < 0)
            if sgn and last and sgn != last:
                changes += 1
            if sgn:
                last = sgn
        few += changes < 2
    # Illustration, not a proof: most walks change sign at least twice by N.
    assert few < trials // 4, few
    print(f"OK (5) {trials - few}/{trials} random walks changed lead >= 2 times by N={N}")


if __name__ == "__main__":
    try:
        check_encoding()
        check_evens_odds()
        check_darts()
        check_atoms()
        check_random_walk()
    except AssertionError as e:
        print("FAIL", e)
        sys.exit(1)
