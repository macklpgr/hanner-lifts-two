"""Second checker for the four integer certificates of Section 6. Python 3 only.

It shares no code with certificates.py. The base polytopes are given by explicit
inequalities, the upper cells come from solving for affine majorants with
rational numbers, and dimensions are ranks. Besides verifying the certificates
it evaluates the bounded sum directly on random decreasing 0/1 functions r.
"""
import json
import random
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path


def rank(rows):
    rows, r = [[Fraction(x) for x in row] for row in rows], 0
    for col in range(len(rows[0]) if rows else 0):
        k = next((i for i in range(r, len(rows)) if rows[i][col]), None)
        if k is None:
            continue
        rows[r], rows[k] = rows[k], rows[r]
        for i in range(len(rows)):
            if i != r and rows[i][col]:
                q = rows[i][col] / rows[r][col]
                rows[i] = [x - q * y for x, y in zip(rows[i], rows[r])]
        r += 1
    return r


def solve(rows, rhs):
    """The solution of a square system, or None if it is singular."""
    n = len(rows)
    a = [[Fraction(x) for x in row] + [Fraction(y)] for row, y in zip(rows, rhs)]
    for i in range(n):
        k = next((k for k in range(i, n) if a[k][i]), None)
        if k is None:
            return None
        a[i], a[k] = a[k], a[i]
        a[i] = [x / a[i][i] for x in a[i]]
        for k in range(n):
            if k != i and a[k][i]:
                a[k] = [x - a[k][i] * y for x, y in zip(a[k], a[i])]
    return [row[n] for row in a]


S2 = (-1, 1)
cube = list(product(S2, repeat=4))
cube_facets = [tuple(s * (i == j) for i in range(4)) for j in range(4) for s in S2]
octa = [tuple(s * (i == j) for i in range(3)) for j in range(3) for s in S2]
prism = [x + (t,) for x in octa for t in S2]
prism_facets = [e + (0,) for e in product(S2, repeat=3)] + [(0, 0, 0, s) for s in S2]
bip = [x + (0,) for x in product(S2, repeat=3)] + [(0, 0, 0, t) for t in S2]
bip_facets = [e + (t,) for e in octa for t in S2]
cases = {
    "cube1": (cube, cube_facets, [x[0] * x[1] * x[2] for x in cube]),
    "cube4": (cube, cube_facets, [x[1] * x[2] * x[3] + x[0] * x[2] * x[3] + x[0] * x[1] * x[3] + x[0] * x[1] * x[2] for x in cube]),
    "prism": (prism, prism_facets, [x[3] if x[2] else 0 for x in prism]),
    "bip": (bip, bip_facets, [x[0] * x[1] * x[2] for x in bip]),
}
data = json.loads(Path(__file__).with_name("certificates.json").read_text())
rng = random.Random(28122026)

for name, (v, facets, h) in cases.items():
    n = len(v)
    assert all(sum(a * b for a, b in zip(f, x)) <= 1 for f in facets for x in v)
    walls = [frozenset(i for i in range(n) if sum(a * b for a, b in zip(f, v[i])) == 1) for f in facets]
    K = {frozenset(range(n))}
    for w in walls:
        K |= {k & w for k in K if k & w}
    assert len(K) == 81 and all(h[v.index(tuple(-c for c in x))] == -h[i] for i, x in enumerate(v))

    full = set()
    for I in combinations(range(n), 5):
        c = solve([(1,) + v[i] for i in I], [h[i] for i in I])
        if c is None:
            continue
        gap = [c[0] + sum(a * b for a, b in zip(c[1:], x)) - y for x, y in zip(v, h)]
        if min(gap) == 0:
            full.add(frozenset(i for i in range(n) if gap[i] == 0))
    cells, new = set(full), set(full)
    while new:
        new = {c & w for c in new for w in list(full) + walls if c & w} - cells
        cells |= new
    order = lambda fs: sorted(fs, key=lambda f: (len(f), sorted(f)))
    K, O = order(K), order(cells)
    dim = {f: rank([[a - b for a, b in zip(v[i], v[min(f)])] for i in f]) for f in O}
    # Each carrier has cells of alternating sum one, so the cells tile the base.
    car = {f: min((k for k in K if f <= k), key=len) for f in O}
    for k in K:
        d = rank([[a - b for a, b in zip(v[i], v[min(k)])] for i in k])
        assert sum((-1) ** (d - dim[f]) for f in O if car[f] == k) == 1

    pairs = [(s, f) for s in K for f in O if f <= s]
    covers = [(g, f) for g in O for f in O if f < g and dim[f] + 1 == dim[g]]
    den, y, z = data[name]
    assert len(y) == len(pairs) and len(z) == len(covers)
    assert all(isinstance(t, int) for t in [den] + y + z)
    assert den == 1 and all(-1 <= t <= 1 for t in y) and all(t >= 0 for t in z)
    sure = {f for f in O if len(f) <= 2 and f in K}
    zstar = sum(k in cells for k in K)

    coeff = {f: 0 for f in O}
    for t, (s, f) in zip(y, pairs):
        for g in O:
            if f <= g <= s:
                coeff[g] += t * (-1) ** (dim[g] - dim[f])
    for t, (g, f) in zip(z, covers):
        coeff[g] += t
        coeff[f] -= t
    bound = sum(c if f in sure else min(c, 0) for f, c in coeff.items())
    assert bound >= len(O) >= 81 + zstar

    # Direct evaluation on decreasing functions with r = 1 on vertices and edges.
    up = {(s, f): [(g, (-1) ** (dim[g] - dim[f])) for g in O if f <= g <= s] for s, f in pairs}
    least = None
    for run in range(60):
        keep = set(sure)
        for f in rng.sample(O, rng.randint(0, 6) if run % 2 else rng.randint(0, 60)) if run else O:
            keep |= {g for g in O if g <= f}
        total = sum(abs(sum(e for g, e in up[p] if g in keep)) for p in pairs)
        assert total >= len(O)
        least = total if least is None else min(least, total)
    print(f"{name}: cells {len(O)}, unsubdivided base faces {zstar}, certified bound {bound}, "
          f"surplus {len(O) - 81 - zstar}, least value on 60 random r {least}")
print("PASS")
