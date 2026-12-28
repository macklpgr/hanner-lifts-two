"""Exact face lattices of small polytopes, in integers. Python 3 only.

facets(points) is the double description method. Faces are bit masks of points.
"""
from fractions import Fraction
from math import gcd


def primitive(u):
    g = 0
    for x in u:
        g = gcd(g, x)
    return tuple(x // g for x in u)


def start(rows):
    """Indices of a row basis and the dual basis, scaled to integer vectors."""
    n = len(rows[0])
    chosen, reduced = [], []
    for i, row in enumerate(rows):
        r = [Fraction(x) for x in row]
        for p, q in reduced:
            r = [a - r[p] * b for a, b in zip(r, q)]
        p = next((j for j in range(n) if r[j]), None)
        if p is None:
            continue
        r = [a / r[p] for a in r]
        reduced = [(k, [a - q[p] * b for a, b in zip(q, r)]) for k, q in reduced] + [(p, r)]
        chosen.append(i)
        if len(chosen) == n:
            break
    if len(chosen) < n:
        raise ValueError("lower-dimensional input")
    a = [[Fraction(x) for x in rows[i]] + [Fraction(j == k) for k in range(n)] for j, i in enumerate(chosen)]
    for i in range(n):
        k = next(k for k in range(i, n) if a[k][i])
        a[i], a[k] = a[k], a[i]
        a[i] = [x / a[i][i] for x in a[i]]
        for k in range(n):
            if k != i and a[k][i]:
                a[k] = [x - a[k][i] * y for x, y in zip(a[k], a[i])]
    rays = []
    for k in range(n):
        col = [a[i][n + k] for i in range(n)]
        den = 1
        for x in col:
            den = den * x.denominator // gcd(den, x.denominator)
        rays.append(primitive([int(x * den) for x in col]))
    return chosen, rays


def facets(points):
    """List of (u, mask): u[0] + u[1:].x >= 0 on the hull, with equality on the points in mask."""
    rows = [(1,) + tuple(p) for p in points]
    chosen, rays = start(rows)
    dot = lambda u, p: sum(a * b for a, b in zip(u, p))
    rays = [(u, sum(1 << i for i in chosen if dot(u, rows[i]) == 0)) for u in rays]
    for i in [i for i in range(len(rows)) if i not in chosen]:
        val = [(dot(u, rows[i]), u, m) for u, m in rays]
        plus = [t for t in val if t[0] > 0]
        minus = [t for t in val if t[0] < 0]
        masks = [m for _, m in rays]
        out = [(u, m) for _, u, m in plus] + [(u, m | 1 << i) for s, u, m in val if s == 0]
        need = len(rows[0]) - 2
        for s, u, m in plus:
            for t, w, k in minus:
                c = m & k
                if bin(c).count("1") < need or sum(1 for q in masks if q & c == c) > 2:
                    continue
                out.append((primitive([s * b - t * a for a, b in zip(u, w)]), c | 1 << i))
        rays = out
    return rays


def faces(points, fs=None):
    """All nonempty faces as masks, the polytope included."""
    fs = [m for _, m in (fs or facets(points))]
    seen, new = set(fs), set(fs)
    while new:
        new = {a & b for a in new for b in fs} - seen
        seen |= new
    seen.discard(0)
    seen.add((1 << len(points)) - 1)
    return seen


def bits(m):
    while m:
        low = m & -m
        yield low.bit_length() - 1
        m ^= low


class Lift:
    """The projection of a full-dimensional hull that forgets the last coordinate."""

    def __init__(self, points):
        self.points = sorted(set(points))
        self.facets = facets(self.points)
        self.faces = faces(self.points, self.facets)
        up = [m for u, m in self.facets if u[-1] < 0]
        low = [m for u, m in self.facets if u[-1] > 0]
        # A face has an exposing objective with positive last entry exactly if it lies in an upper facet.
        self.upper = {f for f in self.faces if any(f & m == f for m in up)}
        self.lower = {f for f in self.faces if any(f & m == f for m in low)}

    def dim(self, f):
        pts = [self.points[i] for i in bits(f)]
        rows = [[Fraction(a - b) for a, b in zip(p, pts[0])] for p in pts[1:]]
        r = 0
        for c in range(len(pts[0])):
            k = next((k for k in range(r, len(rows)) if rows[k][c]), None)
            if k is None:
                continue
            rows[r], rows[k] = rows[k], rows[r]
            for k in range(r + 1, len(rows)):
                if rows[k][c]:
                    q = rows[k][c] / rows[r][c]
                    rows[k] = [x - q * y for x, y in zip(rows[k], rows[r])]
            r += 1
        return r


def carrier_map(points, base):
    """For a list of points in the hull of the base, a function face mask -> mask of base facets containing it."""
    fs = facets(base)
    own = [sum(1 << j for j, (u, _) in enumerate(fs) if u[0] + sum(a * b for a, b in zip(u[1:], p)) == 0) for p in points]
    top = (1 << len(fs)) - 1

    def carrier(f):
        out = top
        for i in bits(f):
            out &= own[i]
        return out
    return carrier, [m for _, m in fs]


def rank2(rows):
    """Rank over the field of two elements, rows as integers."""
    basis = {}
    for r in rows:
        while r:
            h = r.bit_length()
            if h not in basis:
                basis[h] = r
                break
            r ^= basis[h]
    return len(basis)
