"""Random tests of Theorem 2 and of every count in its proof. Exact, Python 3 only.

The points of a random centrally symmetric P have the form (x, s, t). K is the
image under x, Q the image under (x, s), and the fiber of P over every vertex of
K is a segment in the t-direction. Usage: lifts2.py [b [runs [seed]]].
"""
import random
import sys
from itertools import combinations, product
from hull import Lift, carrier_map, faces, facets, rank2

U = 12
neg = lambda p: tuple(-x for x in p)


def join(a, b):
    """Free sum of two vertex lists."""
    z = lambda n: (0,) * n
    return [p + z(len(b[0])) for p in a] + [z(len(a[0])) + p for p in b]


I = [(-U,), (U,)]
times = lambda a, b: [p + q for p in a for q in b]
square = times(I, I)
bases = {
    2: {"square": square},
    3: {"cube": times(square, I), "octahedron": join(join(I, I), I)},
    4: {"4-cube": times(square, square), "cross-polytope": join(join(I, I), join(I, I)),
        "prism": times(I, join(join(I, I), I)), "bipyramid": join(times(square, I), I)},
}


class Data:
    """All quantities of the paper for one P with the vertex segments in the line of the last coordinate."""

    def __init__(self, base, points):
        b = len(base[0])
        P = Lift(points)
        Q = Lift([p[:-1] for p in P.points])
        self.P, self.Q, self.N, self.NQ = P, Q, len(P.faces), len(Q.faces)
        K = faces(base)
        self.NK = len(K)
        carK, wallsK = carrier_map([q[:-1] for q in Q.points], base)
        tags = {}
        for f in K:
            t = sum(1 << j for j, w in enumerate(wallsK) if f & w == f)
            tags[t] = f
        self.tags = tags
        carQ, wallsQ = carrier_map([p[:-1] for p in P.points], Q.points)
        tagQ = {sum(1 << j for j, w in enumerate(wallsQ) if f & w == f): f for f in Q.faces}
        # Upper cells of Q over K, and of P over Q, by carrier.
        self.m = {}
        for c in Q.upper:
            self.m[carK(c)] = self.m.get(carK(c), 0) + 1
        self.mQ = {}
        for c in P.upper:
            k = tagQ[carQ(c)]
            self.mQ[k] = self.mQ.get(k, 0) + 1
        assert set(self.m) == set(tags) and set(self.mQ) == Q.faces
        assert all(x % 2 for x in self.m.values()) and all(x % 2 for x in self.mQ.values())
        self.d = sum(self.mQ.values()) - self.NQ
        self.D = (self.NQ - 3 * self.NK) // 2
        assert self.D >= 0 and (self.NQ - 3 * self.NK) % 2 == 0
        corners = {i for i, q in enumerate(Q.points) if q[:-1] in base}
        cm = sum(1 << i for i in corners)
        self.W = {c for c in Q.upper if not c & cm}
        both = P.upper & P.lower
        single = {tagQ[carQ(f)] for f in both}
        assert len(single) == len(both)
        self.W0 = {c for c in single if c in Q.upper}
        # The identity of Lemma 4.
        assert self.W0 <= self.W and len(single) == 2 * len(self.W0)
        self.g, self.g0 = len(self.W), len(self.W0)
        assert self.N == 9 * self.NK + 6 * self.D + 2 * self.d - 4 * self.g0
        self.carK, self.carQ, self.single = carK, carQ, single

    def section(self):
        """Quantities that need the vertex heights to vanish. Checks Lemmas 5 and 7 and the main inequality, and returns the case."""
        Q, tags, carK = self.Q, self.tags, self.carK
        h = [q[-1] for q in Q.points]
        pos_pts = sum(1 << i for i, x in enumerate(h) if x > 0)
        zero_pts = sum(1 << i for i, x in enumerate(h) if x == 0)
        whole = (1 << len(h)) - 1
        opp = {}
        mirror = [Q.points.index(neg(q)) for q in Q.points]
        inside = {t: sum(1 << i for i in range(len(h)) if carK(1 << i) & t == t) for t in tags}
        for t, m in inside.items():
            mm = 0
            for i in range(len(h)):
                if m >> i & 1:
                    mm |= 1 << mirror[i]
            opp[t] = next(s for s in tags if inside[s] == mm)
        Y = {t for t in tags if inside[t] & pos_pts}
        X = {t for t in Y if opp[t] in Y}
        assert all(c & pos_pts == c for c in self.W)
        g = self.g
        below = lambda s, t: s & t == t  # face s lies in face t
        minimal = [t for t in Y if not any(s != t and below(s, t) for s in Y)]
        n = {t: 0 for t in tags if t not in Y}
        for c in Q.upper - self.W:
            if c & pos_pts:
                n[carK(c & zero_pts)] += 1
        mF = {}
        for t in n:
            over = [s for s in Y if below(t, s)]
            mF[t] = sum(1 for s in over if not any(r != s and below(r, s) for r in over))
        assert all(n[t] % 2 and n[t] >= 2 * mF[t] - 1 for t in n) and g % 2
        G = sum(x - 1 for x in n.values()) // 2
        assert self.D == g - len(X) + 2 * G and g >= 2 * len(minimal) - 1
        codim = {t: self.dimK(t) for t in Y}
        pairsX = {frozenset((t, opp[t])) for t in X if t}
        q = sum(1 for p in pairsX if codim[next(iter(p))] == 1)
        if self.W0:
            has = {t for t in tags if any(below(carK(c), t) for c in self.W0)}
            active = sum(1 for p in {frozenset((t, opp[t])) for t in has if t and opp[t] in has})
            assert self.d >= 2 + 2 * active
            lost = sum(1 for t in minimal if t not in {carK(c) for c in self.W0})
            assert g - self.g0 >= 2 * lost
        a_case = q <= 1
        b_case = all(codim[t] <= 2 for t in Y)
        self.info = dict(q=q, a=len(minimal), G=G, g=g, l=sum(1 for p in pairsX if codim[next(iter(p))] == 2),
                         s=g - self.g0, d=self.d, D=self.D)
        if a_case or b_case:
            assert 3 * self.D + self.d >= 2 * self.g0
        return a_case, b_case

    def dimK(self, t):
        if t not in self.cache:
            cur = [s for s in self.tags if s & t == s]
            # Codimension is the length of a longest chain above.
            level = {s: 0 for s in cur}
            for s in sorted(cur, key=lambda s: bin(s).count("1")):
                level[s] = max([level[r] + 1 for r in cur if r != s and r & s == r] + [0])
            self.cache[t] = level[t]
        return self.cache[t]

    cache = None

    def ranks(self):
        """The rank bound behind Lemma 3: incompatibility on the point fibers has rank at most d."""
        lab = sorted(self.single)
        cells = [set(f for f in lab if f & ~self.shadow(c) == 0) for c in self.P.upper]
        whole = (1 << len(self.Q.points)) - 1
        rows = []
        for f in lab:
            r = 0
            for j, e in enumerate(lab):
                if not any((f | e) & ~w == 0 for w in self.Q.faces if w != whole) and not any(f in c and e in c for c in cells):
                    r |= 1 << j
            rows.append(r)
        assert rank2(rows) <= self.d
        return rank2(rows)

    def shadow(self, c):
        out = 0
        for i, p in enumerate(self.P.points):
            if c >> i & 1:
                out |= 1 << self.Q.points.index(p[:-1])
        return out


def sample(rng, base):
    """A random P with zero vertex heights and a few more points over chosen faces."""
    half = []
    for v in base:
        if v > neg(v):
            m, w = rng.randint(-3, 3) * rng.randint(0, 1), rng.choice((1, 1, 2, 5))
            half += [v + (0, m - w), v + (0, m + w)]
    b = len(base[0])
    walls = [m for _, m in facets(base)]
    K = faces(base)
    low = rng.choice((1, 2, 2, 2, 3))
    codim = {}
    for f in sorted(K, key=lambda f: -bin(f).count("1")):
        codim[f] = max([codim[k] + 1 for k in codim if f & k == f] + [0])
    pool = [f for f in K if codim[f] <= low and codim[f] < b]
    style = rng.randint(0, 2)
    level = 0
    if style == 0 and b >= 3:                       # three or four ridges of two pairs of facets
        opp = lambda m: sum(1 << base.index(neg(base[i])) for i in range(len(base)) if m >> i & 1)
        f1 = rng.choice(walls)
        f2 = rng.choice([w for w in walls if codim.get(w & f1) == 2])
        pick = [f1 & f2, opp(f1 & f2), f1 & opp(f2), opp(f1 & opp(f2))][:rng.choice((3, 4, 4))]
        pick = [f for f in pick if codim.get(f) == 2]
        level = rng.choice((0, 1, 1, 2))
        if rng.random() < .3:
            pick.append(f1)
    else:
        pick = [rng.choice(pool) for _ in range(rng.randint(1, 5 if b < 4 else 4))]
    for f in pick:
        vs = [base[i] for i in range(len(base)) if f >> i & 1]
        if rng.random() < .7:
            x = tuple(sum(c) // len(vs) for c in zip(*vs))
            if any(sum(c) % len(vs) for c in zip(*vs)):
                continue
        else:
            u, w = rng.sample(vs, 2)
            x = tuple((p + q) // 2 for p, q in zip(u, w))
        s = level or (rng.choice((1, 1, 2, 3)) if style != 1 else rng.choice((-2, -1, 1, 2)))
        t = rng.choice((0, 0, 1, -1, 4))
        half.append(x + (s, t))
        if rng.random() < .15:
            half.append(x + (s, t + 1))
    pts = half + [neg(p) for p in half]
    return pts if any(p[-2] for p in pts) else pts + [(0,) * b + (1, 0), (0,) * b + (-1, 0)]


def exceptional():
    """Three and four positive ridges over the cube, with few cells, and all their point fibers."""
    base = sorted(bases[3]["cube"])
    for heights in ({(1, 1): 2, (1, -1): 1, (-1, 1): 1}, {c: 1 for c in product((1, -1), repeat=2)}):
        found = set()
        for t in product((0, 1, -2), (0, 3), (0, 1), (0, 1)):
            for wide in range(1 << len(heights)):
                half = [v + (0, e) for v in base if v > neg(v) for e in (-1, 1)]
                for i, (c, s) in enumerate(heights.items()):
                    half += [(U * c[0], U * c[1], 0, s, t[i] + k) for k in range(1 + (wide >> i & 1))]
                Data.cache = {}
                D = Data(base, half + [neg(p) for p in half])
                assert D.section()[1] and D.N >= 243
                if D.g0:
                    D.ranks()
                i = D.info
                found.add((i["a"], i["l"], i["G"], i["g"]))
        print(f"cube with {len(heights)} positive edges: (a, l, Gamma, g) = {sorted(found)}")


def run(b, runs, seed=28122026):
    rng = random.Random(seed + b)
    for name, base in bases[b].items():
        base = sorted(base)
        tally = {"a": 0, "b": 0, "both": 0, "neither": 0}
        least, types, equal, other = None, set(), 0, None
        for _ in range(runs):
            pts = sample(rng, base)
            Data.cache = {}
            D = Data(base, pts)
            a, c = D.section()
            tally["both" if a and c else "a" if a else "b" if c else "neither"] += 1
            if D.g0 and D.g0 < 14 and b < 4:
                D.ranks()
            i = D.info
            if a or c:
                assert D.N >= 3 ** (b + 2), (base, pts)
                least = D.N if least is None else min(least, D.N)
                equal += D.N == 3 ** (b + 2)
                if i["q"] >= 2:
                    types.add((i["q"], i["a"], i["l"], i["G"], i["g"]))
            else:
                other = D.N if other is None else min(other, D.N)
        hard = sorted(t for t in types if t[0] == 2 and t[1] + 3 * t[3] <= 2 * t[0] + 3 * t[2])
        print(f"{name}: {runs} polytopes of dimension {b + 2}, only (a) {tally['a']}, only (b) {tally['b']}, "
              f"both {tally['both']}, neither {tally['neither']}")
        print(f"   least N under (a) or (b): {least}, bound {3 ** (b + 2)}, reached {equal} times; least N otherwise: {other}")
        print(f"   cases with q = 2 and a + 3 Gamma <= 2q + 3l, as (a, l, Gamma, g): {[t[1:] for t in hard]}")


if __name__ == "__main__":
    args = [int(x) for x in sys.argv[1:]]
    if not args:
        exceptional()
    for b, r in ([(2, 300), (3, 120), (4, 14)] if not args else [(args[0], args[1] if len(args) > 1 else 50)]):
        run(b, r, args[2] if len(args) > 2 else 28122026)
    print("PASS")
