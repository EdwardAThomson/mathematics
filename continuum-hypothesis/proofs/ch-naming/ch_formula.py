#!/usr/bin/env python3
"""Write the continuum hypothesis in Rayo's primitive language and count symbols.

Language: atoms `a in b`, `a = b`; connectives not, and; quantifiers exists,
forall.  Counting follows rayo-notes/convention-notes.md with every operand
parenthesised:  atom 3;  not(A) 3+|A|;  Qx(A) 4+|A|;  (A)and(B) 5+|A|+|B|.
`or`, `implies` are abbreviations and are counted in expanded form.

The sentence used (no ordered pairs, no definition of omega; needs choice):

  Fin(S)   : every nonempty family of subsets of S has a subset-maximal member
  Ctbl(C)  : C is covered by a chain of finite sets
  Inf(X)   : X is nonempty and each element of X belongs to an element of X
             (implies X infinite; holds of omega)
  CH       : there is X with Inf(X) and a chain K of countable sets such that
             every subset of X is a member of a member of K.

A set covered by a chain of countable sets has size at most aleph_1, and under
CH the initial segments of an omega_1-enumeration of P(X) give such a chain.

The script also evaluates the building blocks in the 16-element universe V_4
as a sanity check of the encodings (not of CH itself).
"""
import itertools, sys

_n = itertools.count()
def fresh(): return f"v{next(_n)}"

def In(a, b): return ("in", a, b)
def Eq(a, b): return ("eq", a, b)
def Not(p): return ("not", p)
def And(p, q): return ("and", p, q)
def Ex(f): v = fresh(); return ("ex", v, f(v))
def All(f): v = fresh(); return ("all", v, f(v))
def Or(p, q): return Not(And(Not(p), Not(q)))
def Imp(p, q): return Not(And(p, Not(q)))
def AndL(*ps):
    r = ps[0]
    for p in ps[1:]: r = And(r, p)
    return r
def ExIn(s, f): return Ex(lambda v: And(In(v, s), f(v)))
def AllIn(s, f): return All(lambda v: Imp(In(v, s), f(v)))

def size(p):
    t = p[0]
    if t in ("in", "eq"): return 3
    if t == "not": return 3 + size(p[1])
    if t == "and": return 5 + size(p[1]) + size(p[2])
    return 4 + size(p[2])
def nodes(p):
    t = p[0]
    if t in ("in", "eq"): return 1
    if t == "not": return 1 + nodes(p[1])
    if t == "and": return 1 + nodes(p[1]) + nodes(p[2])
    return 1 + nodes(p[2])

def Sub(a, b): return AllIn(a, lambda z: In(z, b))
def Chain(K): return AllIn(K, lambda a: AllIn(K, lambda b: Or(Sub(a, b), Sub(b, a))))
def Fin(S):
    return All(lambda A: Imp(
        And(Ex(lambda a: In(a, A)), AllIn(A, lambda a: Sub(a, S))),
        ExIn(A, lambda m: AllIn(A, lambda a: Imp(Sub(m, a), Sub(a, m))))))
def Ctbl(C):
    return Ex(lambda D: AndL(Chain(D), AllIn(D, Fin),
                             AllIn(C, lambda c: ExIn(D, lambda d: In(c, d)))))
def Inf(X):
    """Sufficient for X to be infinite: X is nonempty and each of its elements
    belongs to another one.  (A finite nonempty set has an element of maximal
    rank, which belongs to no element of the set.)  omega satisfies it."""
    return And(Ex(lambda y: In(y, X)), AllIn(X, lambda y: ExIn(X, lambda z: In(y, z))))
def Cover(X):
    return Ex(lambda K: AndL(Chain(K), AllIn(K, Ctbl),
        All(lambda r: Imp(Sub(r, X), ExIn(K, lambda c: In(r, c))))))
def CH_v1():
    """First version: X countable and not finite."""
    return Ex(lambda X: AndL(Ctbl(X), Not(Fin(X)), Cover(X)))
def CH():
    """Second version: X only required to satisfy Inf.  If P(X) is covered by a
    chain of countable sets then 2^|X| <= aleph_1, and X is infinite, so CH."""
    return Ex(lambda X: And(Inf(X), Cover(X)))
def Empty(y): return Not(Ex(lambda z: In(z, y)))
def Name(x):
    """x = 1 if CH, x = 0 otherwise."""
    return Or(And(CH(), AndL(Ex(lambda y: In(y, x)), AllIn(x, Empty))),
              And(Not(CH()), Empty(x)))

# ---- sanity check in V_4 -------------------------------------------------
def V(n):
    """The n-th finite stage V_n (V_0 empty, V_4 has 16 elements)."""
    s = []
    for _ in range(n):
        s = [frozenset(c) for k in range(len(s) + 1) for c in itertools.combinations(s, k)]
    return s
def ev(p, env, U):
    t = p[0]
    if t == "in": return env[p[1]] in env[p[2]]
    if t == "eq": return env[p[1]] == env[p[2]]
    if t == "not": return not ev(p[1], env, U)
    if t == "and": return ev(p[1], env, U) and ev(p[2], env, U)
    if t == "ex": return any(ev(p[2], {**env, p[1]: u}, U) for u in U)
    return all(ev(p[2], {**env, p[1]: u}, U) for u in U)

def check():
    U = V(4); ok = True
    for a in U:
        for b in U:
            ok &= ev(Sub("a", "b"), {"a": a, "b": b}, U) == (a <= b)
    for K in U:
        want = all(a <= b or b <= a for a in K for b in K)
        ok &= ev(Chain("K"), {"K": K}, U) == want
    # S in V_3: its subsets lie in V_3 and families of them in V_4
    for S in V(3):
        ok &= ev(Fin("S"), {"S": S}, U)
    # a mutated Fin (asking for a member that is below every other, which fails
    # for families with two incomparable members) must fail somewhere
    def BadFin(S):
        return All(lambda A: Imp(
            And(Ex(lambda a: In(a, A)), AllIn(A, lambda a: Sub(a, S))),
            ExIn(A, lambda m: AllIn(A, lambda a: Sub(a, m)))))
    ok &= not all(ev(BadFin("S"), {"S": S}, U) for S in V(3))
    # Inf must fail on every set of V_4 (all are finite)
    ok &= not any(ev(Inf("X"), {"X": X}, U) for X in U)
    return ok

if __name__ == "__main__":
    for nm, f in [("Sub", Sub("a", "b")), ("Chain", Chain("K")), ("Fin", Fin("S")),
                  ("Ctbl", Ctbl("C")), ("Inf", Inf("X")), ("CH_v1", CH_v1()),
                  ("CH", CH()), ("Name", Name("x"))]:
        print(f"{nm:6s} symbols {size(f):5d}   nodes {nodes(f):4d}")
    print("V_4 sanity check:", "passed" if check() else "FAILED")
