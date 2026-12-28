"""Check of the reduction in Section 5 to two exceptional types. Python 3 only.

A family of words stands for the minimal positive faces: single letters for
facets, pairs of letters for ridges. The program lists every family on three
unsigned letters with at least two opposite pairs of positive facets whose
lower bounds for Gamma do not give a + 3 Gamma > 2q + 3l. A numerical part
checks the bounds used in the text for all q, a, l in a range.
"""
from itertools import combinations, product

n = 3
letters = [(i, s) for i in range(n) for s in (1, -1)]
opp = lambda x: (x[0], -x[1])
ridges = [frozenset(p) for p in combinations(letters, 2) if p[0][0] != p[1][0]]


def components(words):
    left, count = set(words), 0
    while left:
        stack = [left.pop()]
        count += 1
        while stack:
            w = stack.pop()
            near = {v for v in left if not any(opp(x) in v for x in w)}
            left -= near
            stack += near
    return count


def spread(pairs):
    """Least number of zero faces that can carry these pairs of facets: a largest family of
    pairs no two of which can lie over a common face."""
    best = 0

    def grow(chosen, rest):
        nonlocal best
        best = max(best, len(chosen))
        for i, p in enumerate(rest):
            if all(any(opp(x) in q for x in p) for q in chosen):
                grow(chosen + [p], rest[i + 1:])
    grow([], list(pairs))
    return best


seen, tested = {}, 0
for mask in range(1 << len(ridges)):
    R = [r for i, r in enumerate(ridges) if mask >> i & 1]
    used = set().union(*R) if R else set()
    free = [x for x in letters if x not in used]
    for k in range(len(free) + 1):
        for F in combinations(free, k):
            facets = used | set(F)
            q = sum(1 for i in range(n) if (i, 1) in facets and (i, -1) in facets)
            if q < 2:
                continue
            tested += 1
            words = R + [frozenset([x]) for x in F]
            a = len(words)
            l = sum(1 for r in R if frozenset(map(opp, r)) in R) // 2
            gamma = a - components(words)
            if l:
                gamma = max(gamma, 2 * q - 4)
            if a + 3 * gamma > 2 * q + 3 * l:
                continue
            missing = [p for p in combinations(sorted(facets), 2) if p[0][0] != p[1][0] and frozenset(p) not in R]
            gamma = max(gamma, spread(missing))
            if a + 3 * gamma > 2 * q + 3 * l:
                continue
            top = (2 * q + 3 * l - a) // 3
            key = (q, a, l, len(facets), "Gamma from %d to %d" % (gamma, top))
            seen[key] = seen.get(key, 0) + 1
            assert q == 2 and len(facets) == 4 and set(map(len, words)) == {2}
print(tested, "families on three letters, exceptions (q, a, l, positive facets, range):", seen)
assert set(k[:3] for k in seen) == {(2, 3, 1), (2, 4, 2)}

left = set()
for q in range(2, 60):
    for a in range(q, 400):
        for l in range(0, a // 2 + 1):
            if q == 2 and l > 2:
                continue
            pairs = q * (q - 1) // 2
            g = max(a - (4 if a == 4 else 3), 0, (2 * q * (q - 1) - a + pairs - 1) // pairs)
            if l:
                g = max(g, 2 * q - 4)
            if a + 3 * g <= 2 * q + 3 * l:
                left.add((q, a, l, g))
print("numbers (q, a, l, bound for Gamma) not settled by the numerical bounds:", sorted(left))
assert all(q == 2 and a <= 4 or (q, a, l) == (3, 6, 3) for q, a, l, g in left)
print("PASS")
