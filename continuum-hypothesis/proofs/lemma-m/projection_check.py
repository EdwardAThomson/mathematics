"""Brute-force check of the two projection lemmas behind Lemma M (finite toy).

S = R ⋉ P: conditions (q, p), q a partial function N -> {0,1}, p in the full
product of the posets P_t.  (q',p') <= (q,p) iff q' extends q and for every t,
q'(t) == 0 or p'_t <= p_t.  Checked on small finite instances:

  1. <= on S is a preorder.
  2. (q,p) -> q is a projection S -> R.
  3. identity R x P -> S is a projection (Lemma M.1).
  4. for each t0 and each q0 with q0(t0)=0,
     (q,p) -> (q, p with t0 set to top) is a projection
     (R below q0) x P^(t0) -> S below (q0, top)   (Lemma M.2).

Finite posets only illustrate the combinatorics; the infinite supports and
closure are argued on paper.
"""
import itertools, sys

def chain_tree(kind):
    # returns (elements, leq) with element 0 = top
    if kind == "V":      # top > a, top > b, a > a1
        els = [0, 1, 2, 3]
        below = {0: {0, 1, 2, 3}, 1: {1, 3}, 2: {2}, 3: {3}}
    else:                # top > a
        els = [0, 1]
        below = {0: {0, 1}, 1: {1}}
    return els, (lambda x, y: x in below[y])   # x <= y

def run(n_nodes, kind):
    N = range(n_nodes)
    els, leqP = chain_tree(kind)
    Rq = [dict(zip(N, vals)) for vals in itertools.product([None, 0, 1], repeat=n_nodes)]
    Rq = [{t: v for t, v in q.items() if v is not None} for q in Rq]
    Ps = list(itertools.product(els, repeat=n_nodes))
    S = [(i, p) for i in range(len(Rq)) for p in Ps]
    def leqR(i, j):
        a, b = Rq[i], Rq[j]
        return all(t in a and a[t] == v for t, v in b.items())
    def leqS(x, y):
        (i, p), (j, r) = x, y
        if not leqR(i, j): return False
        return all(Rq[i].get(t) == 0 or leqP(p[t], r[t]) for t in N)
    def leqX(x, y):
        (i, p), (j, r) = x, y
        return leqR(i, j) and all(leqP(p[t], r[t]) for t in N)
    bad = 0
    # 1. preorder (transitivity)
    below = {x: [y for y in S if leqS(y, x)] for x in S}
    for x in S:
        for y in below[x]:
            for z in below[y]:
                if not leqS(z, x): bad += 1
    # 2. projection to R
    for x in S:
        i, p = x
        for j in range(len(Rq)):
            if leqR(j, i) and not any(leqR(y[0], j) for y in below[x]): bad += 1
    # 3. identity R x P -> S
    belowX = {x: [y for y in S if leqX(y, x)] for x in S}
    for x in S:
        for y in below[x]:
            if not any(leqS(z, y) for z in belowX[x]): bad += 1
    # 4. sigma for each t0
    for t0 in N:
        top = 0
        for i0, q0 in enumerate(Rq):
            if q0.get(t0) != 0: continue
            dom = [(i, p) for (i, p) in S if leqR(i, i0) and p[t0] == top]
            sig = lambda x: x  # p already has top at t0
            for x in dom:
                sx = sig(x)
                for y in below[sx]:
                    # y is in S below (q0,top) automatically since below sx
                    ok = any(leqX(z, x) and leqS(sig(z), y) for z in dom)
                    if not ok: bad += 1
    print(f"nodes={n_nodes} P_t={kind}: |S|={len(S)} failures={bad}")
    return bad

total = run(2, "V") + run(3, "I")
sys.exit(1 if total else 0)
