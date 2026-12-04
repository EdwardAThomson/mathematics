#!/usr/bin/env python3
"""Symbol prices of the two sides of CH in Rayo's primitive language.

Companion to CH-PRICE-BOTH-SIDES.md.  Reuses the encoder and the counting
convention of ch_formula.py (atom 3; not(A) 3+|A|; Qx(A) 4+|A|;
(A)and(B) 5+|A|+|B|; `or`, `implies` counted expanded).

New building block:

  Small_k(C) : C is covered by a subset-chain of sets each satisfying Small_{k-1},
               with Small_{-1} = Fin.  So Small_0 = Ctbl, and (with choice)
               Small_k(C) holds iff |C| <= aleph_k.

  Le_n       : exists X with Inf(X) such that P(X) is covered by a chain of
               Small_{n-1} sets, i.e. 2^aleph_0 <= aleph_n.  Le_1 is CH*.

  MA1        : Martin's axiom for aleph_1 dense sets, stated for posets of
               the form (P, subset) (every poset embeds this way: p -> down-set
               of p), with 'filter' replaced by 'directed subset'.

The script also checks Small_k, Comp and Dense against their meanings on V_4
(Small_0 must hold on every set of V_3; this tests the encoding only).
"""
import itertools
from ch_formula import (In, Eq, Not, And, Ex, All, Or, Imp, AndL, ExIn, AllIn,
                        size, nodes, Sub, Chain, Fin, Ctbl, Inf, CH, Empty, V, ev)

def Small(k, C):
    if k < 0: return Fin(C)
    return Ex(lambda D: AndL(Chain(D), AllIn(D, lambda d: Small(k - 1, d)),
                             AllIn(C, lambda c: ExIn(D, lambda d: In(c, d)))))

def Le(n):
    """2^aleph_0 <= aleph_n  (n >= 1)."""
    return Ex(lambda X: And(Inf(X), Ex(lambda K: AndL(
        Chain(K), AllIn(K, lambda c: Small(n - 1, c)),
        All(lambda r: Imp(Sub(r, X), ExIn(K, lambda c: In(r, c))))))))

def Eq_n(n):
    """2^aleph_0 = aleph_n."""
    return Le(1) if n == 1 else And(Le(n), Not(Le(n - 1)))

def Num(x, m):
    """x is the von Neumann numeral m, for m = 1, 2 (m = 0 is Empty)."""
    if m == 0: return Empty(x)
    if m == 1: return AndL(Ex(lambda y: In(y, x)), AllIn(x, Empty))
    if m == 2:  # x = {0, 1}: has an empty element, a nonempty element, all elements are 0 or 1
        return AndL(ExIn(x, Empty), ExIn(x, lambda y: Not(Empty(y))),
                    AllIn(x, lambda y: AllIn(y, Empty)))
    raise ValueError

def IndexName(N):
    """x = n iff 2^aleph_0 = aleph_n, for n = 1..N (names nothing if the continuum is larger)."""
    parts = [And(Eq_n(n), Num("x", n)) for n in range(1, N + 1)]
    r = parts[0]
    for p in parts[1:]: r = Or(r, p)
    return r

def Comp(p, q, P): return ExIn(P, lambda r: And(Sub(r, p), Sub(r, q)))
def Antichain(A, P):
    return And(Sub(A, P), AllIn(A, lambda a: AllIn(A, lambda b: Or(Eq(a, b), Not(Comp(a, b, P))))))
def CCC(P): return All(lambda A: Imp(Antichain(A, P), Ctbl(A)))
def Dense(D, P): return And(Sub(D, P), AllIn(P, lambda p: ExIn(D, lambda d: Sub(d, p))))
def Directed(G):
    return AllIn(G, lambda g: AllIn(G, lambda h: ExIn(G, lambda k: And(Sub(k, g), Sub(k, h)))))
def MA1():
    def conclusion(P, F):
        return Ex(lambda G: AndL(Sub(G, P), Directed(G),
                                 AllIn(F, lambda D: ExIn(G, lambda g: In(g, D)))))
    def hyp(P, F):
        return And(Small(1, F), AllIn(F, lambda D: Dense(D, P)))
    return All(lambda P: Imp(CCC(P), All(lambda F: Imp(hyp(P, F), conclusion(P, F)))))

def check():
    U = V(4); ok = True
    for C in V(3):  # finite, and {C} is in V_4, so Ctbl must hold
        ok &= ev(Small(0, "C"), {"C": C}, U)
    for P in U:
        for p in P:
            for q in P:
                want = any(r <= p and r <= q for r in P)
                ok &= ev(Comp("p", "q", "P"), {"p": p, "q": q, "P": P}, U) == want
        for D in U:
            want = D <= P and all(any(d <= p for d in D) for p in P)
            ok &= ev(Dense("D", "P"), {"D": D, "P": P}, U) == want
    return ok

if __name__ == "__main__":
    rows = [("CH* (= Le_1)", CH()), ("not CH*", Not(CH())),
            ("Small_0 = Ctbl", Ctbl("C")), ("Small_1", Small(1, "C")), ("Small_2", Small(2, "C")),
            ("2^aleph0 <= aleph_2", Le(2)), ("2^aleph0 = aleph_2", Eq_n(2)),
            ("2^aleph0 <= aleph_3", Le(3)), ("2^aleph0 = aleph_3", Eq_n(3)),
            ("index name, n in {1,2}", IndexName(2)),
            ("CCC(P)", CCC("P")), ("MA_aleph1", MA1())]
    for nm, f in rows:
        print(f"{nm:26s} symbols {size(f):6d}   nodes {nodes(f):5d}")
    assert size(Le(1)) == size(CH())
    print("V_4 sanity check (Comp, Dense on V_4; Small_0 on V_3):",
          "passed" if check() else "FAILED")
