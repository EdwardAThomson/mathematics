"""Small finite fields GF(p^k) as integer tables (elements 0..q-1, base-p digits
= coefficients of a polynomial in x modulo a fixed irreducible)."""
import itertools


def _poly_mulmod(a, b, mod, p):
    # a, b, mod: coefficient lists, low degree first; mod monic of degree k
    k = len(mod) - 1
    res = [0] * (2 * k)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                res[i + j] = (res[i + j] + ai * bj) % p
    for d in range(len(res) - 1, k - 1, -1):
        c = res[d]
        if c:
            for i in range(k + 1):
                res[d - k + i] = (res[d - k + i] - c * mod[i]) % p
    return res[:k]


def _irreducible(p, k):
    for tail in itertools.product(range(p), repeat=k):
        mod = list(tail) + [1]
        if mod[0] == 0:
            continue
        # irreducible iff no roots and no factor; brute force: x^(p^k) = x and
        # x^(p^(k/r)) != x for prime r | k  (Rabin) -- simpler: check field-ness by
        # requiring every nonzero element to be invertible.
        q = p ** k
        els = [list(e) for e in itertools.product(range(p), repeat=k)]
        ok = True
        for e in els[1:]:
            if not any(_poly_mulmod(e, f, mod, p) == [1] + [0] * (k - 1) for f in els[1:]):
                ok = False
                break
        if ok:
            return mod
    raise ValueError


class GF:
    def __init__(self, p, k=1):
        self.p, self.k, self.q = p, k, p ** k
        q = self.q
        digits = [[(e // p ** i) % p for i in range(k)] for e in range(q)]
        enc = lambda d: sum(c * p ** i for i, c in enumerate(d))
        self.add = [[enc([(a + b) % p for a, b in zip(digits[x], digits[y])]) for y in range(q)] for x in range(q)]
        self.neg = [enc([(-a) % p for a in digits[x]]) for x in range(q)]
        if k == 1:
            self.mul = [[(x * y) % p for y in range(q)] for x in range(q)]
        else:
            mod = _irreducible(p, k)
            self.mul = [[enc(_poly_mulmod(digits[x], digits[y], mod, p)) for y in range(q)] for x in range(q)]
        self.inv = [None] + [next(y for y in range(1, q) if self.mul[x][y] == 1) for x in range(1, q)]

    def sub(self, a, b):
        return self.add[a][self.neg[b]]

    def div(self, a, b):
        return self.mul[a][self.inv[b]]

    def subfield(self, j):
        """Elements of GF(p^j) inside GF(p^k), j | k: fixed points of x -> x^(p^j)."""
        out = []
        for x in range(self.q):
            y = x
            for _ in range(j):
                y = self.pow(y, self.p)
            if y == x:
                out.append(x)
        return out

    def pow(self, a, e):
        r = 1
        for _ in range(e):
            r = self.mul[r][a]
        return r


def normalize(F, v):
    """Normalise a homogeneous triple: first nonzero coordinate = 1."""
    for c in v:
        if c:
            ic = F.inv[c]
            return tuple(F.mul[ic][x] for x in v)
    raise ValueError('zero vector')


def cross(F, u, v):
    m, s = F.mul, F.sub
    return (s(m[u[1]][v[2]], m[u[2]][v[1]]),
            s(m[u[2]][v[0]], m[u[0]][v[2]]),
            s(m[u[0]][v[1]], m[u[1]][v[0]]))


def line_through(F, c, x):
    """Normalised line (as homogeneous triple) through projective points c != x."""
    return normalize(F, cross(F, c, x))
