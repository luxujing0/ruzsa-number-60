"""Optional cross-check for 60. Python 3.9+, standard library only.

Only the cut lists and polygon subdivision are taken from geometry60.
At each sample point intersect the original windows and compute the
largest overlap of the resulting arcs on a circle. The subdivision itself
is certified separately in geometry60.py.
"""
from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import lcm
from geometry60 import DOMAINS, cells, setup

E = ((0, 1, 2), (4, 5, 6), (8, 11), (12, 15))
PAIRS = tuple(combinations_with_replacement(range(4), 2))
LIFTS = tuple(product(range(-1, 4), range(-5, 4)))


def check(ok):
    if not ok:
        raise ArithmeticError("independent window check failed")


def mode(s):
    if abs(s) <= 33:
        return 1 if s >= 0 else 2
    return 0 if s >= 0 else 3


PATTERNS = {tuple(mode(x-h*d+z) for h, z in LIFTS)
            for x in range(-200, 201) for d in range(17)}


@lru_cache(None)
def patterns_on(keys):
    return {tuple(m[k] for k in keys) for m in PATTERNS}


@lru_cache(None)
def phases(i, j, target):
    return tuple(e % 2 for e in E[i] if target-e in E[j])


@lru_cache(30000)
def maximum(unit, left, right, v, shifts):
    # Intersect actual windows with reflected windows. A full period
    # contributes one away from endpoints. The remainder is a circle arc.
    base, arcs = 0, []
    for a, b in left:
        for c, d in right:
            lo, hi = max(a, v-d), min(b, v-c)
            if lo < hi:
                whole, rem = divmod(hi-lo, unit)
                base += whole*len(shifts)
                if rem:
                    arcs.extend(((lo-t*(unit//2)) % unit, rem) for t in shifts)
    # Evaluate just to the right of each arc start. Exact endpoints
    # cannot add a hit to open intervals.
    return base + max((sum((x-y) % unit < n for y, n in arcs)
                       for x, _ in arcs), default=0)


def aggregate(w):
    a, b, c, d, e, f, g, h, i, j = w
    return a+b+max(c, e)+max(d, f)+g+h+i+j


def costs(target, t, unit, gamma, windows):
    rows = [[], [], [], []]
    for i, j in PAIRS:
        v = abs(t-(i+j)*gamma)
        values = []
        for q in range(3):
            shifts = phases(i, j, target-q)
            value = maximum(unit, windows[i], windows[j], v, shifts) if shifts else 0
            values.append(value*(1+(i != j)))
        a, b, c = values
        pos, neg = max(a, b), max(b, c)
        rows[0].append(2*pos)
        rows[1].append(pos+(b if i != j else pos))
        rows[2].append(neg+(b if i != j else neg))
        rows[3].append(2*neg)
    return tuple(map(aggregate, rows))


def examine(region, digit):
    _, cuts = setup(digit, region)
    polygons = cells(cuts, DOMAINS[region])
    vectors, strips = set(), 0
    for poly in polygons:
        g, gamma = [sum(col)/len(poly) for col in zip(*poly)]
        unit = 24*lcm(g.denominator, gamma.denominator)
        p, b = int(g*unit), int(gamma*unit)
        hstep = (p-unit)//2+2*b if region == "A" else 7*unit//2-p//3+2*b
        r0, r1, r2 = 3*unit//2, (unit+p//2)//2, (p-unit)//2
        ends = ((-r2, -r2+unit), (r2-unit, r2))
        windows = (((-r0, r0),), ((-r1, r1),), ends, ends)
        marks = sorted(x for a, u, w in cuts
                       if 0 <= (x := a*unit+u*p+w*b) <= 12*p)
        check(marks[0] == 0 and marks[-1] == 12*p)
        for lo, hi in zip(marks, marks[1:]):
            check(lo < hi and (lo+hi) % 24 == 0)
            center = (lo+hi)//24
            row = []
            for k, (h, z) in enumerate(LIFTS):
                t = center+h*hstep+z*p
                target = digit+9*h
                if 0 <= target <= 32 and -2*r2 < t < 6*b+2*r2:
                    v = costs(target, t, unit, b, windows)
                    if any(v):
                        row.append((k, v))
            vectors.add(tuple(row))
            strips += 1
    high = 0
    for row in vectors:
        keys = tuple(k for k, _ in row)
        for modes in patterns_on(keys):
            high = max(high, sum(v[m] for (_, v), m in zip(row, modes)))
    check(high <= 60)
    print(region, digit, len(polygons), strips, len(vectors), high, flush=True)
    return len(polygons), strips


if __name__ == "__main__":
    print("lifts and patterns", len(LIFTS), len(PATTERNS))
    check((len(LIFTS), len(PATTERNS)) == (45, 664))
    print("region digit polygons strips vectors peak")
    for region, expected in (("A", (368, 18564)), ("B", (2975, 189870))):
        results = [examine(region, digit) for digit in range(10)]
        check(tuple(map(sum, zip(*results))) == expected)
    print("PASS")
