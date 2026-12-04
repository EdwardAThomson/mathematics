"""Toy check of Theorem F (UNIFORM-KEY-LEMMA.md, Pass 3).

Non-stationary automata on N states, alphabet X = {0,1,2,3}, transitions
tau_j : S x X -> S chosen at random per level (mostly permutations, so that
the eventual minimal rank m is often > 1).

Check, for each random instance: build the default as a concatenation of
minimal-rank ("collapse") words found by exhaustive search over image sets
(horizon 8 blocks), cut into cells, one cell per collapse word. For every
single departure (block j, value v) in an early cell, search (exhaustively,
by dynamic programming over cells) for a repair: at most one changed block
in every other cell after the next one, default elsewhere. Report whether
the branch can end in the default's state. Theorem F says it always can.
The script records the eventual rank m of each instance (m = 4 means the
transitions were all permutations: the group case of PR #105 Thm 3.2).
Run: python3 collapse_repair_check.py
"""
import random, itertools

X = range(4)

def make(L, N, perm_bias, rng):
    taus = []
    for _ in range(L):
        t = []
        for x in X:
            if rng.random() < perm_bias:
                p = list(range(N)); rng.shuffle(p); t.append(p)
            else:
                t.append([rng.randrange(N) for _ in range(N)])
        taus.append(t)
    return taus

def img(taus, j, S, x):
    return frozenset(taus[j][x][s] for s in S)

def min_rank_word(taus, K, Kmax, N):
    """BFS over image sets from level K; return (rank, word) of the best
    word ending at or before Kmax."""
    layer = {frozenset(range(N)): []}
    best = (N, [])
    for j in range(K, Kmax):
        new = {}
        for S, w in layer.items():
            for x in X:
                T = img(taus, j, S, x)
                if T not in new:
                    new[T] = w + [x]
        layer = new
        for S, w in layer.items():
            if len(S) < best[0] or (len(S) == best[0] and len(w) < len(best[1])):
                best = (len(S), w)
    return best

def run(word, taus, K, s):
    for i, x in enumerate(word):
        s = taus[K + i][x][s]
    return s

def instance(rng, N=4, L=60, perm_bias=0.9):
    taus = make(L, N, perm_bias, rng)
    # build default from collapse words of rank m = rank from level 0 (horizon 8)
    cells, default, K = [], [], 0
    while K < L - 8:
        r, w = min_rank_word(taus, K, K + 8, N)
        if not w:
            w = [0]
        cells.append((K, K + len(w), r))
        default += w
        K += len(w)
    Kend = K
    m = max(c[2] for c in cells)
    start = 0
    d_end = run(default, taus, 0, start)
    # repair check by DP over cells: departures in a middle cell
    def repairable(dep_cell, j, v):
        pat = list(default)
        pat[j] = v
        # DP over cells after dep_cell+1 (non-adjacent), choose default or one change
        s0 = run(pat[:cells[dep_cell + 2][0]], taus, 0, start) if dep_cell + 2 < len(cells) else None
        if s0 is None:
            return None
        reach = {s0}
        idx = dep_cell + 2
        while idx < len(cells):
            a, b, _ = cells[idx]
            nxt = set()
            for s in reach:
                nxt.add(run(default[a:b], taus, a, s))
                if idx % 2 == dep_cell % 2:   # use every other cell for letters
                    for jj in range(a, b):
                        for xx in X:
                            w = list(default[a:b]); w[jj - a] = xx
                            nxt.add(run(w, taus, a, s))
            reach = nxt
            idx += 1
        return d_end in reach
    tested = ok = 0
    for dc in range(1, min(4, len(cells) - 6)):
        a, b, _ = cells[dc]
        for j in range(a, b):
            for v in X:
                res = repairable(dc, j, v)
                if res is None:
                    continue
                tested += 1; ok += res
    return m, tested, ok, len(cells)

if __name__ == "__main__":
    rng = random.Random(20261201)
    tot_t = tot_ok = 0
    ms = {}
    for t in range(60):
        m, tested, ok, nc = instance(rng)
        ms[m] = ms.get(m, 0) + 1
        tot_t += tested; tot_ok += ok
    print("eventual ranks seen:", dict(sorted(ms.items())))
    print("departures tested:", tot_t, "repairable:", tot_ok)
    assert tot_ok == tot_t, "a departure could not be repaired"
    print("all checks pass")
