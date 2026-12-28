"""Exact finite check for the four exceptional height patterns of Section 6.

Run with python3 check/certificates.py. Python 3 only.
The adjacent JSON file has the integer witnesses. No solver is used.
"""
from itertools import combinations, product
from math import prod
from pathlib import Path
import json

SIGNS = (-1, 1)

def instances():
    cube = list(product(SIGNS, repeat=4))
    yield 'cube1', cube, [prod(x[:3]) for x in cube]
    yield 'cube4', cube, [prod(x) * sum(x) for x in cube]
    octa = [tuple(s * (i == j) for i in range(3))
            for j in range(3) for s in SIGNS]
    prism = [x + (t,) for x in octa for t in SIGNS]
    yield 'prism', prism, [abs(x[2])*x[3] for x in prism]
    bip = [x + (0,) for x in product(SIGNS, repeat=3)]
    bip += [(0, 0, 0, t) for t in SIGNS]
    yield 'bip', bip, [prod(x[:3]) for x in bip]

def determinant(rows):
    # Fraction-free elimination.
    a = [list(row) for row in rows]
    sign, divisor = 1, 1
    for i in range(len(a)-1):
        k = next((k for k in range(i,len(a)) if a[k][i]), None)
        if k is None:
            return 0
        if k != i:
            a[i], a[k] = a[k], a[i]
            sign *= -1
        for k in range(i+1,len(a)):
            for j in range(i+1,len(a)):
                num = a[k][j] * a[i][i] - a[k][i] * a[i][j]
                assert num % divisor == 0
                a[k][j] = num // divisor
        divisor = a[i][i]
    return sign*a[-1][-1]

def supporting_sets(rows, subsets, upwards):
    sets = set()
    for I in subsets:
        # Signed cofactor vector normal to the chosen rows.
        u = [(-1)**i * determinant([rows[j][:i]+rows[j][i+1:] for j in I])
             for i in range(len(I)+1)]
        if upwards and not u[-1]:
            continue
        vals = [sum(t*c for t,c in zip(row,u)) for row in rows]
        if max(vals) == min(vals) or min(vals) < 0 < max(vals):
            continue
        if upwards and (min(vals)+max(vals))*u[-1] > 0:
            continue
        sets.add(frozenset(i for i,v in enumerate(vals) if v == 0))
    return sets

def ordered(roots,cutters):
    faces = roots.copy()
    for f in cutters:
        faces |= {f & g for g in faces if f & g}
    return sorted(faces,key=lambda f:(len(f), sorted(f)))

def system(v,h):
    I = range(len(v))
    rows = [(1,) + p for p in v]
    walls = supporting_sets(rows,combinations(I,4),False)
    lifted = [r + (z,) for r,z in zip(rows,h)]
    upper = supporting_sets(lifted,combinations(I,5),True)
    K = ordered({frozenset(I)}, walls)
    O = ordered(upper, upper|walls)
    assert len(K)==81
    dim = {}
    for f in O:
        dim[f] = max([1+dim[g] for g in dim if g < f]+[0])
    rows = []
    for s in K:
        for f in O:
            if f <= s:
                rows.append([(j,(-1)**(dim[g]-dim[f]))
                             for j,g in enumerate(O) if f <= g <= s])
    covers = [(i,j) for i,f in enumerate(O) for j,g in enumerate(O)
              if g<f and dim[g]+1==dim[f]]
    fixed = {i for i,f in enumerate(O) if len(f)<=2 and f in K}
    return O, rows, covers, fixed, len(set(O) & set(K))

def check(name,sys,witness):
    O, rows, covers, fixed, zstar = sys
    den, y, z = witness
    assert type(den) is int and den>0
    assert len(y)==len(rows) and len(z)==len(covers)
    coeff = [0]*len(O)
    for val, row in zip(y,rows):
        assert type(val) is int and abs(val)<=den
        for j,t in row:
            coeff[j] += t*val
    for val,(i,j) in zip(z,covers):
        assert type(val) is int and val>=0
        coeff[i] += val
        coeff[j] -= val
    bound = sum(c if i in fixed else min(c,0) for i,c in enumerate(coeff))
    assert bound >= den*len(O)
    assert len(O) >= 81+zstar
    print(name, 'cells', len(O), 'rows', len(rows), 'covers', len(covers),
          'fixed', len(fixed), 'shared', zstar, 'bound', f'{bound}/{den}')

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    data = json.loads(Path(__file__).with_name('certificates.json').read_text())
    for name,v,h in instances():
        check(name,system(v,h),data[name])
