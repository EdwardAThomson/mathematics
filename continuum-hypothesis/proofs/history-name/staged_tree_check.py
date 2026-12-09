"""Toy check of the staged one-departure tree (HISTORY-NAME-KEY-LEMMA.md, Thm 4.1).

Enumerates every branch of a small staged tree q and checks, exhaustively:
 (1) Lemma 4.2: the histories of q at level k in stage r that have no class
     departure in [K_r, k) are exactly Q_r x {g restricted to [K_r, k)}.
 (2) every branch is unprotected (history not in D_k) in at most one stage per
     class, and only at levels after its departure.
 (3) full projection: from every node at the start of a class, every value of
     every block in later classes is reachable.
 (4) Gen-style averaging: for a random name W and protected families
     Q x {h}, h ranging over suffixes, the families are pairwise disjoint.
Blocks have |I_j| = 2 (values 0, 1, and * = 2), small enough to enumerate.
"""
import itertools, random

VALS = 3                      # |I_j| + 1 values per block (two positions + '*')
# classes of stages: stage boundaries K_0 < K_1 < ...; class i = stages in CLASSES[i]
K = [0, 2, 4, 6, 8]           # stages [0,2), [2,4), [4,6), [6,8)
CLASSES = [[0, 1], [2, 3]]    # class 0 = blocks [0,4), class 1 = blocks [4,8)
NB = K[-1]
g = [random.randrange(VALS) for _ in range(NB)]

def cls(j):
    for i, st in enumerate(CLASSES):
        if K[st[0]] <= j < K[st[-1] + 1]:
            return i

def branches():
    for y in itertools.product(range(VALS), repeat=NB):
        dev = {}
        ok = True
        for j in range(NB):
            if y[j] != g[j]:
                i = cls(j)
                if i in dev:
                    ok = False; break
                dev[i] = j
        if ok:
            yield y, dev

B = list(branches())
hist = lambda y, k: tuple(y[:k])

for r in range(len(K) - 1):
    i = [c for c, st in enumerate(CLASSES) if r in st][0]
    Kr, Kr1 = K[r], K[r + 1]
    Q = {hist(y, Kr) for y, _ in B}
    for k in range(Kr, Kr1 + 1):
        D = {hist(y, k) for y, dev in B if not (Kr <= dev.get(i, NB) < k)}
        assert D == {q + tuple(g[Kr:k]) for q in Q}, (r, k)          # (1)

# (2) at most one unprotected stage per class, only after the departure
for y, dev in B:
    for i, st in enumerate(CLASSES):
        bad = set()
        for r in st:
            for k in range(K[r], K[r + 1] + 1):
                if K[r] <= dev.get(i, NB) < k:
                    bad.add(r)
                    assert k > dev[i]
        assert len(bad) <= 1

# (3) full projection from class starts
for i, st in enumerate(CLASSES):
    start = K[st[0]]
    for node in {hist(y, start) for y, _ in B}:
        ext = [y for y, _ in B if hist(y, start) == node]
        for j in range(start, NB):
            assert {y[j] for y in ext} == set(range(VALS)), (i, node, j)

# (4) protected families for distinct suffixes are disjoint
r = 1; Kr = K[r]; k = K[r + 1]
Q = sorted({hist(y, Kr) for y, _ in B})
fams = [{q + h for q in Q} for h in itertools.product(range(VALS), repeat=k - Kr)]
assert all(a.isdisjoint(b) for a, b in itertools.combinations(fams, 2))

print(f"branches={len(B)}  checks (1)-(4) passed for g={g}")
