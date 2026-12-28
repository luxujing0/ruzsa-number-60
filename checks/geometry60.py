"""Geometry certificate for the bound 60. Python 3.9+, standard library only.

An affine form (c,u,v) denotes c+u*g+v*gamma. Each indicator is represented
by an open interval in 12T with affine endpoints. All comparisons are exact.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import gcd

DIGITS = [(0, 1, 2), (4, 5, 6), (8, 11), (12, 15)]
PAIRS = list(combinations_with_replacement(range(4), 2))

def rectangle(a, b, u, v):
    return [(a, u), (b, u), (b, v), (a, v)]


DOMAINS = {
    'A': rectangle(F(14, 3), F(19, 4), F(1, 2), F(3, 2)),
    'B': rectangle(F(24, 5), F(5), F(11, 10), F(3, 2))
}
ZERO, TOP = (0, 0, 0), (0, 12, 0)


def require(condition):
    if not condition:
        raise ArithmeticError("geometry check failed")


def value(line, point):
    return line[0] + line[1]*point[0] + line[2]*point[1]


def equality_line(a, b):
    """Canonical integer equation for a=b."""
    q = tuple(x-y for x, y in zip(a, b))
    d = gcd(*q)
    require(d > 0)
    if next(x for x in q if x) < 0:
        d = -d
    return tuple(x//d for x in q)


@lru_cache(None)
def multiplicity(i, j, target):
    return sum(x+y == target for x in DIGITS[i] for y in DIGITS[j])


def indicators(region, h, z, i, j, n):
    """Emit one open interval for each unit of the per-root bound."""
    if not n:
        return
    # 12*(T+h*H+z*g-k*gamma) = 12T - C.
    # H=(g-1)/2+2*gamma in A and H=7/2-g/3+2*gamma in B.
    if region == 'A':
        C = (6*h, -6*h-12*z, 12*(i+j)-24*h)
    else:
        C = (-42*h, 4*h-12*z, 12*(i+j)-24*h)

    def box(a, b):
        # |12T-C| < 3*(a + b*g)
        return (C[0]-3*a, C[1]-3*b, C[2]), (C[0]+3*a, C[1]+3*b, C[2])

    if j < 2:  # full/full
        require(n <= 3)
        for ell in range(4 if i == 1 else 3):
            a = 12-4*(i+j)-4*ell
            yield box(a, i+j)
            if n == 3:
                yield box(a, i+j)
            if n >= 2 and ell < 3:
                yield box(a-2, i+j)
    elif i < 2:  # full/ends
        require(n == 1)
        yield box(4-4*i, 2+i)
        yield box(12-4*i, i-2)
    else:  # ends/ends
        require(n <= 2)
        yield box(4, 0)
        if n == 1:
            yield box(-16, 4)
        elif region == 'A':  # mu=g-9/2
            yield box(22, -4)
            yield box(2, 0)
            yield box(20, -4)
        else:  # mu=5-g
            yield box(-16, 4)
            yield box(2, 0)
            yield box(-18, 4)
        # Same-end contributions, each with two disjoint intervals.
        for r in range(n):
            low, high = box(-4-2*r, 4)
            a, b = box(-12+2*r, 4)
            yield low, a
            yield b, high


def area2(poly):
    return sum(poly[i-1][0]*p[1] - poly[i-1][1]*p[0] for i, p in enumerate(poly))


def split(poly, q):
    """Clip a convex polygon on both sides of the affine equation q=0."""
    f = [value(q, p) for p in poly]
    if min(f) >= 0 or max(f) <= 0:
        return [poly]
    a, b = [], []
    for i, u in enumerate(poly):
        v = poly[i-1]
        if f[i]*f[i-1] < 0:
            x = f[i]/(f[i]-f[i-1])
            cross = tuple(r+(s-r)*x for r, s in zip(u, v))
            require(value(q, cross) == 0)
            a.append(cross)
            b.append(cross)
        if f[i] >= 0:
            a.append(u)
        if f[i] <= 0:
            b.append(u)
    require(area2(a) > 0 and area2(b) > 0 and area2(a)+area2(b) == area2(poly))
    return [a, b]


def cells(cuts, domain):
    """Partition the parameter domain by all changes of order of endpoints."""
    polys = [domain]
    for q in sorted({equality_line(a, b) for a, b in combinations(cuts, 2)}):
        f = [value(q, p) for p in domain]
        if min(f) < 0 < max(f):
            polys = [piece for p in polys for piece in split(p, q)]
    require(sum(map(area2, polys)) == area2(domain))
    return polys


def setup(e, region):
    domain = DOMAINS[region]
    cuts = {ZERO, TOP}
    data = {}
    for h, z in product(range(-1, 4), range(-5, 4)):
        geo = [[], []]
        for shift in (0, -1):
            for i, j in PAIRS:
                options = []
                for q in (0, 1):
                    terms = []
                    n = multiplicity(i, j, e+9*h+shift-q)
                    for a, b in indicators(region, h, z, i, j, n):
                        # Restrict to 0 < 12T < 12g using affine tests at vertices.
                        if all(value(a, p) >= value(TOP, p) for p in domain):
                            continue
                        if all(value(b, p) <= 0 for p in domain):
                            continue
                        if all(value(a, p) <= 0 for p in domain):
                            a = ZERO
                        if all(value(b, p) >= value(TOP, p) for p in domain):
                            b = TOP
                        cuts.update((a, b))
                        terms.append((a, b))
                    options.append(terms)
                geo[-shift].append(options)
        if any(t for rows in geo for opts in rows for t in opts):
            data[h, z] = geo
    return data, sorted(cuts)


def patterns(keys):
    # The four modes enumerate all horizontal carries.
    # The extremes +/-100 already include every value beyond them.
    def mode(s):
        if s > 33:
            return 0
        if s >= 0:
            return 1
        if s >= -33:
            return 2
        return 3

    return sorted({tuple(mode(x-h*d+z) for h, z in keys)
                   for d in range(17) for x in range(-100, 101)})


@lru_cache(None)
def contribution(counts, mode):
    W = {}
    for (i, j), (a, b) in zip(PAIRS, counts):
        first = max(a, b)
        if mode and i != j:
            second = b if mode == 1 else a
        else:
            second = first
        W[i, j] = (1+(i != j))*(first+second)
    singles = ((0, 0), (0, 1), (1, 3), (2, 2), (2, 3), (3, 3))
    return (sum(W[k] for k in singles) + max(W[0, 2], W[1, 1])
            + max(W[0, 3], W[1, 2]))


def solve(e, region):
    data, cuts = setup(e, region)
    polys = cells(cuts, DOMAINS[region])
    modes = patterns(list(data))
    rows_seen = set()
    strips = 0
    for poly in polys:
        point = tuple(sum(t)/len(t) for t in zip(*poly))
        order = sorted(cuts, key=lambda a: value(a, point))
        require(len({value(a, point) for a in order}) == len(order))
        for v in poly:
            values = [value(a, v) for a in order]
            require(values == sorted(values))
        rank = {a: i for i, a in enumerate(order)}
        # Cache identical vectors only after evaluating all four modes.
        # Every strip is represented by the rank of its left endpoint.
        rows = [[] for _ in range(rank[TOP]-rank[ZERO])]
        for geo in data.values():
            events = [[] for _ in order]
            for shift, section in enumerate(geo):
                for pair, options in enumerate(section):
                    for q, terms in enumerate(options):
                        for a, b in terms:
                            if rank[a] < rank[b]:
                                events[rank[a]].append((shift, pair, q, 1))
                                events[rank[b]].append((shift, pair, q, -1))
            counts = [[[0, 0] for _ in PAIRS] for _ in range(2)]
            for y, changes in enumerate(events[:rank[TOP]]):
                for shift, pair, q, delta in changes:
                    counts[shift][pair][q] += delta
                if y >= rank[ZERO]:
                    if changes or y == rank[ZERO]:
                        a, b = [tuple(map(tuple, seq)) for seq in counts]
                        # Far negative (mode 3) uses the shifted digits b
                        # without a root restriction, hence contribution(b, 0).
                        costs = (contribution(a, 0), contribution(a, 1),
                                 contribution(b, 2), contribution(b, 0))
                    rows[y-rank[ZERO]].append(costs)
        rows_seen.update(map(tuple, rows))
        strips += len(rows)
    peak = 0
    for row in rows_seen:
        require(len(row) == len(data))
        for mode in modes:
            bound = sum(cost[i] for cost, i in zip(row, mode))
            require(bound <= 60)
            peak = max(peak, bound)
    print(region, e, len(cuts), len(polys), strips, len(rows_seen), len(modes), peak,
          flush=True)
    return len(polys), strips


if __name__ == "__main__":
    print("region e cuts polygons strips vectors patterns peak")
    for region in DOMAINS:
        totals = [solve(e, region) for e in range(10)]
        print(region, "polygons and strips:", *map(sum, zip(*totals)))
    print("PASS")
