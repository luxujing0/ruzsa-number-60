"""Regenerate the optional candidate lists for Params.Finite (Python 3.9+).

The Lean verifier checks every used interval including primality, arithmetic
and adjacency, so this search program is outside the trusted proof base.
All paths below are relative to the directory containing this file.
"""
from math import isqrt
from pathlib import Path

BASE = Path(__file__).resolve().parent
FIRST = 100_000_001
NEXT = 457_429_345


def usable(p, limit):
    if p < 1324 or any(p % d == 0 for d in range(2, isqrt(p) + 1)):
        return False
    return p >= 100_000 or any(
        a <= limit and 264 * max(5, a) + 4 <= p and pow(a, p // 2, p) != 1
        for a in (2, 3, 5, 7, 11))


def prime_chain():
    p = 3299
    while True:
        yield p
        if p >= 512_000_000:
            return
        q = isqrt(4745 * p * p // 4670)
        while q > p and not usable(q, 11):
            q -= 1
        if q <= p:
            raise ValueError(f"No eligible successor of {p}")
        p = q


def middle_rows():
    for p in range(1490, 3401):
        if 45 * p * p < FIRST or not usable(p, 5):
            continue
        for d in range(17):
            Q = 9 * p - d
            for V in range((28*p-4)//6, 5*p):
                j = 2 * V + 1
                if 48*p <= 5*j <= 50*p:
                    t = (15*Q+5)*j
                    left, right = (t-195*p+29)//30, (t-171*p)//30
                elif 28*p <= 3*j and 2*j <= 19*p:
                    t = (2*Q-1)*j
                    left, right = (t-10*p+3)//4, (t-2*p)//4
                else:
                    continue
                if left <= NEXT and right >= FIRST:
                    yield left, right, (p*17+d)*18000+V


def greedy():
    rows = sorted(middle_rows())
    i, start = 0, FIRST
    while start <= NEXT:
        end, best = start - 1, None
        while i < len(rows) and rows[i][0] <= start:
            _, hi, candidate = rows[i]
            if hi > end:
                end, best = hi, candidate
            i += 1
        if best is None:
            raise ValueError(f"Gap at {start}")
        yield best
        start = end + 1


def export(name, values):
    rows = list(values)
    (BASE/name).write_bytes("".join(f"{n}\n" for n in rows).encode("ascii"))
    print(name, len(rows), rows[0], rows[-1])


if __name__ == "__main__":
    export("Primes.txt", prime_chain())
    export("Middle.txt", greedy())

