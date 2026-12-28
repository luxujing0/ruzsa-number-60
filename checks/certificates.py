"""Read the Lean input tables directly and repeat small exact checks in Python.

The endpoint and cost functions are shared with geometry60.py. The tree walk,
vertex tests, and the arithmetic for the two compressed lists are independent
of the Lean checker. No Lean installation or nonstandard packages are needed.
"""
from functools import lru_cache
from itertools import product
from math import isqrt
from pathlib import Path
import re
from construct import coefficients

from geometry60 import (PAIRS, TOP, ZERO, contribution, indicators, multiplicity,
                        patterns, require)

HERE = Path(__file__).resolve().parent
FORMAL = HERE.parent / "formal"


@lru_cache(None)
def eligible(p):
    require(p >= 1324 and all(p % i for i in range(2, isqrt(p)+1)))
    # Euler's criterion. Find the actual first nonresidue also for large p.
    n = 2
    while n < p and pow(n, p//2, p) == 1:
        n += 1
    require(n < p and pow(n, p//2, p) == p-1 and 264*max(5, n) <= p-4)


def parameters():
    for name, start, end, length in (
            ("Middle", 100_000_000, 457_432_496, 87_443),
            ("Primes", 457_429_345, 11_254_161_847_105_852_586, 1_542)):
        values = (FORMAL / "Params" / (name+".txt")).read_text("ascii").splitlines()
        require(len(values) == length)
        reached = start
        for value in values:
            k = int(value)
            if name == "Middle":
                pd, V = divmod(k, 18_000)
                p, d = divmod(pd, 17)
                j, Q = 2*V+1, 9*p-d
                if 28*p <= 3*j and 2*j <= 19*p:
                    t = (2*Q-1)*j
                    lo, hi = (t-10*p+3)//4, (t-2*p)//4
                else:
                    require(48*p <= 5*j <= 50*p)
                    t = (15*Q+5)*j
                    lo, hi = (t-195*p+29)//30, (t-171*p)//30
            else:
                p = k
                require(p >= 3299)
                lo, hi = (42030*p*p+999)//1000, 42705*p*p//1000
            eligible(p)
            require(lo <= hi and lo <= reached+1)
            reached = max(reached, hi)
        require(reached == end)
        print(name, length, "checked through", reached)


def small_rows():
    # The full sums and the extrema for the bounds below come from bridge60.cpp.
    src = (FORMAL / "Bridge" / "Data.lean").read_text("utf8")
    inputs = {}
    caps = {}
    previous = 4549
    for line in src.splitlines():
        if not line.strip().startswith("⟨"):
            continue
        fields, inverse, table = [list(map(int, re.findall(r"\d+", t))) for t in line.split("#")]
        p, lo, hi, b, shift = fields
        require(lo == previous+1 and lo <= hi)
        previous = hi
        require(len(inverse) == 4)
        require(all(x*y % p == 1 for x, y in zip(inverse, coefficients(p, False))))
        if lo <= 36963:
            require(not table and 54*p*p <= 3*lo)
        else:
            require(len(table) == 61 and table[0] == 54*p*p <= 2*lo)
            require(all(a >= b0 for a, b0 in zip(table, table[1:])))
            caps[lo] = (hi, table)
        inputs[lo] = p, hi, b, shift
    require(len(inputs) == 167 and len(caps) == 157 and previous == 100000000)
    for line in (HERE / "bridge60.txt").read_text("utf-8-sig").splitlines():
        label, *fields = line.split()
        if label in ("fold", "window"):
            p, lo, hi, _, b, s = map(int, fields)
            pr, top, br, shift = inputs.pop(lo)
            require((p, hi, b) == (pr, top, br) and (s-shift) % (9*p*p) == 0)
    require(not inputs)
    print("Bridge: 167 contiguous rows, inverses and shifts checked, 157 monotone tables")
    return caps


def check_extrema(lines):
    """Compare Lean's actual bounds with independently reconstructed sum histograms."""
    caps = small_rows()
    for line in lines:
        key, *pairs = line.split()
        require(key == "caps" and len(pairs) == 122)
        low, high, *entries = map(int, pairs)
        upper, table = caps.pop(low)
        require(upper == high)
        for j, (left, right) in enumerate(zip(entries[::2], entries[1::2]), 1):
            if right < 0:
                require(left == table[0] and right == -1)
                continue
            require(0 <= left <= right < table[0])
            require(right <= table[j] and table[61-j] < left+low)
    require(not caps)
    print("Bridge: 157 cap tables checked against reconstructed extrema")


def leaves(tokens, tri):
    token = next(tokens)
    if token == "L":
        yield tri
        return
    require(token == "(" and next(tokens) == "S")
    i, u, v = (int(next(tokens)) for _ in range(3))
    require(0 <= i <= 2 and min(u, v) >= 0)
    a, b, c = tri[i:] + tri[:i]
    w = tuple((u+1)*x+(v+1)*y for x, y in zip(a, b))
    yield from leaves(tokens, (a, w, c))
    yield from leaves(tokens, (w, b, c))
    require(next(tokens) == ")")


def tables(region, e, corners):
    # Preserve the raw affine endpoints. In particular, do not clip them
    # to the range of T before applying the vertex tests.
    atoms, keys, blocks = {}, [], []
    for h, z in product(range(-1, 4), range(-5, 4)):
        choices = []
        for shift in (0, -1):
            for i, j in PAIRS:
                for q in (0, 1):
                    n = multiplicity(i, j, e+9*h+shift-q)
                    group = []
                    for left, right in indicators(region, h, z, i, j, n):
                        if (less(evaluate(left, corners), evaluate(TOP, corners))
                                and max(evaluate(right, corners)) > 0):
                            group.append(atoms.setdefault((left, right), len(atoms)))
                    choices.append(group)
        if any(choices):
            keys.append((h, z))
            blocks.append(choices)
    return list(atoms), blocks, patterns(keys)


def evaluate(affine, tri):
    x, y, z = affine
    return tuple(x*p+y*g+z*j for p, g, j in tri)


def less(a, b):
    return any(x < y for x, y in zip(a, b))


def tree_check(region, e, encoded):
    if region == "A":
        corners = ((12, 56, 6), (12, 57, 6), (12, 57, 18), (12, 56, 18))
    else:
        corners = ((10, 48, 11), (10, 50, 11), (10, 50, 15), (10, 48, 15))
    a, b, c, d = corners
    atoms, blocks, masks = tables(region, e, corners)
    forms = {ZERO, TOP} | {f for pair in atoms for f in pair}

    @lru_cache(None)
    def maximum(active):
        costs = []
        for block in blocks:
            count = [sum(active[o] for o in group) for group in block]
            vals = tuple(zip(count[::2], count[1::2]))
            costs.append((contribution(vals[:10], 0), contribution(vals[:10], 1),
                          contribution(vals[10:], 2), contribution(vals[10:], 0)))
        return max(sum(row[m] for row, m in zip(costs, mask)) for mask in masks)

    tokens = iter(re.findall(r"[^\s()]+|[()]", encoded.replace(",", " , ")))
    count, peak, tests = 0, 0, 0
    for number, root in enumerate(((a, b, c), (a, d, c))):
        if number:
            require(next(tokens) == ",")
        for tri in leaves(tokens, root):
            count += 1
            val = {f: evaluate(f, tri) for f in forms}
            retained = [(i, val[l], val[r]) for i, (l, r) in enumerate(atoms)
                        if less(val[l], val[TOP]) and max(val[r]) > 0]
            for v in {val[ZERO]} | {l for _, l, _ in retained if max(l) > 0}:
                active = [False]*len(atoms)
                for i, l, r in retained:
                    active[i] = (l == v or less(l, v)) and less(v, r)
                tests += 1
                peak = max(peak, maximum(tuple(active)))
                require(peak <= 60)
    require(next(tokens, None) is None and count >= 2)
    print(region, e, "leaves", count, "endpoint tests", tests, "peak", peak, flush=True)
    return count, peak


def geometry():
    src = (FORMAL / "Geo" / "Trees.lean").read_text("utf8")
    matches = re.findall(r"\|\s*(false|true),\s*(\d+)\s*=>\s*⟨([^⟩]*)⟩", src)
    require(len(matches) == 20)
    data = {(b, int(e)): text for b, e, text in matches}
    for region, b, total in (("A", "false", 275), ("B", "true", 195)):
        values = [tree_check(region, e, data[b, e]) for e in range(10)]
        require(sum(n for n, _ in values) == total and max(p for _, p in values) == 60)


if __name__ == "__main__":
    small_rows()
    parameters()
    geometry()
    print("PASS")
