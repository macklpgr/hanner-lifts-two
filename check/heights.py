"""Random tests of Section 6: base dimension four and vertex heights that are not linear.

For Q over one of the four Hanner 4-polytopes, with single points over all base
edges, it checks 3D >= 2g, D >= g for the four exceptional patterns, the contact
estimate of Lemma 10 together with (17), and the local bounds (14) and (15). It
also builds six-polytopes P and counts their faces. Exact, Python 3 only.
"""
import random
import sys
from itertools import combinations, product
from hull import Lift, bits, carrier_map, faces, facets
from lifts2 import Data, bases, neg, U

rng = random.Random(28122026)
S = lambda x: [c // U for c in x]


def height(name, special):
    if name == "4-cube":
        l = rng.choice(([1, 0, 0, 0], [1, 1, 1, 1])) if special else [rng.randint(0, 2) for _ in range(4)]
        def h(x):
            x = S(x); p = x[0] * x[1] * x[2] * x[3]
            return sum(a * p * c for a, c in zip(l, x))
    elif name == "prism":
        a = [0, 0, 1] if special else rng.sample((-2, -1, 0, 1, 2), 3)
        def h(x):
            x = S(x)
            return x[0] * a[next(i for i in range(3) if x[i + 1])]
    else:
        def h(x):
            x = S(x)
            return x[0] * x[1] * x[2]
    return h


def lifted(name, base, special):
    h, scale = height(name, special), rng.choice((1, 2, 6))
    if all(h(v) == 0 for v in base):
        return None
    lin = [rng.randint(-1, 1) for _ in range(4)]
    low = [(v, scale * h(v) + sum(a * c for a, c in zip(lin, S(v)))) for v in base]
    K = sorted(faces(base), key=lambda f: (-bin(f).count("1"), f))
    codim = {}
    for f in K:
        codim[f] = max([codim[k] + 1 for k in codim if f & k == f] + [0])
    extra = []
    for _ in range(rng.randint(0, 4)):
        f = rng.choice([k for k in K if codim[k] <= rng.choice((0, 1, 2, 2))])
        vs = [base[i] for i in bits(f)]
        if any(sum(c) % len(vs) for c in zip(*vs)):
            continue
        extra.append((tuple(sum(c) // len(vs) for c in zip(*vs)), rng.randint(-6, 6)))
    return h, low, extra, codim


def count(base, low, extra):
    pts = [v + (z,) for v, z in low + extra]
    Q = Lift(pts + [neg(p) for p in pts])
    car, walls = carrier_map([q[:-1] for q in Q.points], base)
    tags = {sum(1 << j for j, w in enumerate(walls) if f & w == f): f for f in faces(base)}
    corner = sum(1 << i for i, q in enumerate(Q.points) if q[:-1] in base)
    m, g = {t: 0 for t in tags}, {t: 0 for t in tags}
    for c in Q.upper:
        m[car(c)] += 1
        g[car(c)] += not c & corner
    return Q, tags, m, g


def main(runs, full):
    for name in ("4-cube", "prism", "bipyramid"):
        base = sorted(bases[4][name])
        least, contact, small, done = None, None, None, 0
        while done < runs:
            special = rng.random() < .5
            made = lifted(name, base, special)
            if made is None:
                continue
            h, low, extra, codim = made
            special = special or name == "bipyramid"
            done += 1
            Q, tags, m, g = count(base, low, extra)
            D, G = (len(Q.faces) - 243) // 2, sum(g.values())
            assert 3 * D >= 2 * G, (name, low, extra)
            least = min(3 * D - 2 * G, least if least is not None else 10 ** 9)
            if special:
                assert D >= G
                om = count(base, low, [])[0]
                omega = sum(1 for _ in om.upper)
                value = sum(m.values()) - G
                assert value >= omega
                contact = min(value - omega, contact if contact is not None else 10 ** 9)
            H = {v: z for v, z in low}
            for t, f in tags.items():
                vs = [base[i] for i in bits(f)]
                rows = [[1] + [c // U for c in v] + [H[v]] for v in vs]
                bent = rank(rows) > rank([r[:-1] for r in rows])
                term = 3 * (m[t] - 1) - 2 * g[t]
                assert term >= (6 if bent else 0)
                if bent and name == "prism" and len(vs) == 6 and len({h(v) for v in vs}) == 6 - (0 in {h(v) for v in vs}):
                    assert term >= 12
        if done:
            print(f"{name}: {done} lifts Q, least 3D - 2g = {least}, least surplus in the contact estimate {contact}")
        if full and done:
            for _ in range(full):
                made = None
                while made is None:
                    made = lifted(name, base, True)
                h, low, extra, _ = made
                half = [v + (z, a) for v, z in low if v > neg(v) for a in (rng.randint(-2, 0), rng.randint(1, 3))]
                half += [x + (z, rng.randint(-1, 1)) for x, z in extra]
                D = Data(base, half + [neg(p) for p in half])
                assert D.N >= 729
                small = min(D.N, small or 10 ** 9)
            print(f"   {full} six-polytopes P over it, least number of faces {small}, bound 729")


def rank(rows):
    from fractions import Fraction
    rows, r = [[Fraction(x) for x in row] for row in rows], 0
    for c in range(len(rows[0])):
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


if __name__ == "__main__":
    args = [int(x) for x in sys.argv[1:]] or [40, 3]
    main(args[0], args[1] if len(args) > 1 else 0)
    print("PASS")
