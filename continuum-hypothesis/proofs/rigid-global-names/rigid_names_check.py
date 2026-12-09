"""Toy checks for RIGID-GLOBAL-NAMES.md (PR: Conjecture 5.2 test).

Blocks take values 0..3; alpha(v) = v & 1, beta(v) = v >> 1, so value 0 is
the null value (alpha = beta = 0). All checks are exhaustive on small cases
except (6), which is Monte Carlo.

(1) Chain name Q_k = sum_{j<k-1} alpha_j beta_{j+1} (mod 2): the
    isolated-departure tree has full projection above every node and Q is
    constant on it (Prop 2.2).
(2) Chain name is stage-rigid: E_n^{K'} separates c, c' whenever
    alpha_{K'-1} differs (Prop 2.1(c)).
(3) Chain name is structured on random grouped products: rho^i = 0 once
    two complete groups lie below K (Prop 2.1(b)).
(4) Quadratic name over a random graph: the veto tree {beta_j L_j = 0} has
    Q identically 0 and full projection at every block with a neighbour
    above the node (Prop 2.4).
(5) Group names over S3 without full support: every departure in a stage
    can be repaired to the default stage product (Theorem 3.2 core step).
(6) Majority of ANDs over a matching: window pivot probability decays
    like 1/sqrt(m) (Prop 1.2).
"""
import itertools, random

V = range(4)
al = lambda v: v & 1
be = lambda v: v >> 1
random.seed(1)

# ---------- (1) chain name, isolated departures ----------
def chainQ(y, k):
    return sum(al(y[j]) * be(y[j + 1]) for j in range(k - 1)) % 2

def check1(n=8):
    tree = [y for y in itertools.product(V, repeat=n)
            if all(not (y[j] and y[j + 1]) for j in range(n - 1))]
    assert all(chainQ(y, k) == 0 for y in tree for k in range(n + 1))
    nodes = {y[:m] for y in tree for m in range(n + 1)}
    for t in nodes:
        m = len(t)
        for j in range(m + 1, n):
            vals = {y[j] for y in tree if y[:m] == t}
            assert vals == set(V), (t, j, vals)
    return len(tree)

# ---------- (2) rigidity of the chain name ----------
def check2(Kp=4, tail=2):
    k = Kp + tail
    hist = list(itertools.product(V, repeat=Kp))
    tails = list(itertools.product(V, repeat=tail))
    sig = {c: tuple(chainQ(c + h, k) for h in tails) for c in hist}
    for c in hist:
        for d in hist:
            same = sig[c] == sig[d]
            pred = chainQ(c, Kp) == chainQ(d, Kp) and al(c[-1]) == al(d[-1])
            assert same == pred
    return True

# ---------- (3) chain name structured on grouped products ----------
def random_grouped_product(n):
    groups, j = [], 0
    while j < n:
        L = random.randint(1, 3)
        G = list(range(j, min(n, j + L)))
        allz = list(itertools.product(V, repeat=len(G)))
        while True:
            Z = random.sample(allz, random.randint(1, len(allz)))
            if all({z[i] for z in Z} == set(V) for i in range(len(G))):
                break
        groups.append((G, Z))
        j += L
    return groups

def check3(trials=200, n=9):
    zero_count = 0
    for _ in range(trials):
        gp = random_grouped_product(n)
        if len(gp) < 3:
            continue
        # K = start of the last group; histories = products of earlier Z's
        K = gp[-1][0][0]
        earlier = [Z for G, Z in gp[:-1]]
        if sum(1 for _ in earlier) < 2:
            continue
        hists = [sum(p, ()) for p in itertools.product(*earlier)]
        if len(hists) > 4000:
            continue
        tails = gp[-1][1]
        k = n
        for h in tails:
            vals = {chainQ(c + h, k) for c in hists}
            assert vals == {0, 1}
        zero_count += 1
    return zero_count

# ---------- (4) veto tree for random-graph quadratic ----------
def check4(n=8, trials=20):
    done = 0
    for _ in range(trials):
        N = {j: [i for i in range(j) if random.random() < 0.5] for j in range(n)}
        L = lambda y, j: sum(al(y[i]) for i in N[j]) % 2
        Q = lambda y: sum(be(y[j]) * L(y, j) for j in range(len(y))) % 2
        tree = [y for y in itertools.product(V, repeat=n)
                if all(be(y[j]) * L(y, j) == 0 for j in range(n))]
        assert all(Q(y) == 0 for y in tree)
        nodes = {y[:m] for y in tree for m in range(n + 1)}
        for t in nodes:
            m = len(t)
            for j in range(m, n):
                if any(i >= m for i in N[j]):
                    vals = {y[j] for y in tree if y[:m] == t}
                    assert vals == set(V), (t, j)
        done += 1
    return done

# ---------- (5) group names over S3 ----------
S3 = list(itertools.permutations(range(3)))
mul = lambda a, b: tuple(a[b[i]] for i in range(3))  # a after b
e = (0, 1, 2)

def check5(trials=30, Lst=6):
    ok = 0
    for _ in range(trials):
        gens = [(1, 0, 2), (0, 2, 1)]  # transpositions generating S3
        # each block: map X_j -> S3, default value 0 -> random default element,
        # other values -> default times an element of a small set (no full support)
        blocks = []
        for j in range(Lst):
            d = random.choice(S3)
            B = [e] + [random.choice(gens) for _ in range(3)]
            blocks.append([mul(d, b) for b in B])  # A_j(v) = d * b_v
        def prod(z):
            p = e
            for j, v in enumerate(z):
                p = mul(blocks[j][v], p)
            return p
        target = prod((0,) * Lst)
        pats = {}
        for z in itertools.product(V, repeat=Lst):
            if prod(z) == target:
                for j, v in enumerate(z):
                    pats[(j, v)] = True
        if len(pats) == 4 * Lst:
            ok += 1
    return ok

# ---------- (6) majority of ANDs over a matching ----------
def check6(ms=(16, 64, 256, 1024), window=2, samples=20000):
    out = []
    for m in ms:
        piv = 0
        for _ in range(samples):
            rest = sum(1 for _ in range(m - window) if random.random() < 0.25)
            thr = m // 4
            # window pairs contribute 0..window; pivotal iff rest+0 < thr <= rest+window
            if rest < thr <= rest + window:
                piv += 1
        out.append((m, piv / samples))
    return out

if __name__ == "__main__":
    print("(1) chain, isolated-departure tree: branches =", check1(), "OK")
    print("(2) chain rigidity at the last window block: OK", check2())
    print("(3) chain structured on grouped products: trials with rho=0 =", check3())
    print("(4) veto tree for random-graph quadratics: graphs checked =", check4())
    print("(5) S3 group names, stage of 6 blocks: repairable instances =", check5(), "/ 30")
    print("(6) majority-of-ANDs window pivot probability:", check6())
