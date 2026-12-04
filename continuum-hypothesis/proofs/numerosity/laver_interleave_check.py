"""Sanity check for Lemma 1 of LAVER-COMPLEMENTATION.md.

F(x) = union of [b_{2j}, b_{2j+1}) where b_n(x) = n + max(x(0..n)).
Lemma 1: every Laver tree has branches x, y with F(x) ∩ F(y) finite,
and branches x', y' with F(x') ∪ F(y') cofinite.

We test it on Laver trees given by successor functions, including a
*rigid* one (distinct nodes have disjoint successor sets), which is the
case that blocked the tree-isomorphism method of PR #63 (Thm C).
Intervals are handled exactly (no enumeration of huge numbers).
Run: python3 laver_interleave_check.py
"""
import random

def b(x, n):
    return n + max(x[: n + 1])

def F_intervals(x, start):
    """Even intervals [b_{2j}, b_{2j+1}) with 2j >= start, as a list."""
    out = []
    n = start if start % 2 == 0 else start + 1
    while n + 1 < len(x):
        out.append((b(x, n), b(x, n + 1)))
        n += 2
    return out

def make_tree(kind, seed):
    codes = {}
    rng = random.Random(seed)
    def code(u):
        if u not in codes:
            codes[u] = len(codes) + 1
        return codes[u]
    def next_succ(u, bound):
        """Least element of succ(u) that is > bound."""
        if kind == "rigid":           # succ(u) = {2^c (2j+1)}: pairwise disjoint
            c = code(u)
            j = max(0, (bound // (2 ** c) - 1) // 2)
            while (2 ** c) * (2 * j + 1) <= bound:
                j += 1
            return (2 ** c) * (2 * j + 1)
        else:                         # sparse random infinite successor sets
            v = bound + 1
            h = hash((u, seed)) & 0xFFFF
            while (v * 2654435761 + h) % 7 != 0:
                v += 1
            return v + rng.randrange(0, 3) * 7
    return next_succ

def total_overlap(I, J):
    i = j = 0
    tot = 0
    while i < len(I) and j < len(J):
        lo, hi = max(I[i][0], J[j][0]), min(I[i][1], J[j][1])
        if lo < hi:
            tot += 1
        if I[i][1] < J[j][1]:
            i += 1
        else:
            j += 1
    return tot

def gaps_uncovered(I, J, upto):
    """Count maximal gaps in the union of I and J below `upto` (after the first point)."""
    allI = sorted(I + J)
    cur = allI[0][1]
    gaps = 0
    for lo, hi in allI[1:]:
        if lo >= upto:
            break
        if lo > cur:
            gaps += 1
        cur = max(cur, hi)
    return gaps

def check(kind, seed, stem):
    nxt = make_tree(kind, seed)
    def extend(x, y, order, steps):
        top = 1 + max([0] + [b(z, len(z) - 1) for z in (x, y) if z])
        for _ in range(steps):
            for who in order:
                br = x if who == "x" else y
                v = nxt(tuple(br), top)
                br.append(v)
                top = max(top, b(br, len(br) - 1)) + 1
        return x, y
    def start():
        x, y = list(stem), list(stem)
        if len(stem) % 2:                 # one coordinate each, to reach an even index
            x, y = extend(x, y, "xy", 1)
        return x, y
    # disjoint pattern: in each block of two indices, choose x x then y y
    x, y = start()
    s0 = len(x)
    x, y = extend(x, y, "xxyy", 12)
    disjoint_ok = total_overlap(F_intervals(x, s0), F_intervals(y, s0)) == 0
    # covering pattern: x y once, then blocks x x y y (offset by one index)
    x2, y2 = start()
    s0 = len(x2)
    x2, y2 = extend(x2, y2, "xy", 1)
    x2, y2 = extend(x2, y2, "xxyy", 12)
    I2, J2 = F_intervals(x2, s0), F_intervals(y2, s0)
    upto = min(I2[-1][0], J2[-1][0])
    cover_ok = gaps_uncovered(I2, J2, upto) == 0
    return disjoint_ok, cover_ok

if __name__ == "__main__":
    bad = 0
    trials = 0
    for kind in ("rigid", "random"):
        for seed in range(40):
            for stem in ((), (3,), (5, 1), (2, 9, 4)):
                d, c = check(kind, seed, stem)
                trials += 1
                if not (d and c):
                    bad += 1
                    print("FAIL", kind, seed, stem, d, c)
    print(f"{trials} trials, {bad} failures")
