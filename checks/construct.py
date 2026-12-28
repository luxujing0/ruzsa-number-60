"""Construct the set for a given m, using only Python's standard library.

Examples:
    python construct.py 119746461 --target 19076647 --output basis.txt
    python construct.py 5000 --check
    python construct.py 100000000000000 --parameters
The proof does not depend on this helper. It uses trial division, so choosing
a prime may be slow for extremely large arguments. --check is quadratic in
the size of the set and needs an array of length m.
"""
from argparse import ArgumentParser
from math import isqrt
from pathlib import Path

DIGITS = [(0, 1, 2), (4, 5, 6), (8, 11), (12, 15)]


def isprime(p):
    return p >= 2 and (p == 2 or (p % 2 and
           all(p % j for j in range(3, isqrt(p)+1, 2))))


def nonsquare(a, p):
    return pow(a % p, (p-1)//2, p) == p-1


def coefficients(p, use_table):
    if use_table:
        n = next(i for i in range(2, p) if nonsquare(i, p))
        if n >= 5:
            a = [n, n-1, n-2, n-3]
        elif n == 3 or not nonsquare(3, p):
            a = [1, 2, 3, 4]
        elif nonsquare(5, p):
            a = [5, 4, 3, 2]
        else:
            a = [4, 1, -2, -5]
    else:
        t = next(i for i in range(1, p//2-2)
                 if nonsquare(i*(i+1)*(i+2)*(i+3), p))
        a = [t, t+1, t+2, t+3]
    if not nonsquare(a[0]*a[2], p):
        a.reverse()
    return a


def parameters(m):
    if m <= 0:
        raise ValueError("The modulus must be positive.")
    if m <= 4549:
        return ("initial",)
    if m <= 100000000:
        rows = Path(__file__).with_name("bridge60.txt").read_text(encoding="utf-8-sig")
        for row in rows.splitlines():
            fields = row.split()
            if fields[0] not in ("fold", "window"):
                continue
            p, left, high, _, b, shift = map(int, fields[1:])
            if left <= m <= high:
                return fields[0], p, high, b, shift
        raise ValueError("Missing row in bridge60.txt")

    if 1000*m >= 9*4670*3299**2:
        # First integer p with 9*4745*p^2 >= 1000*m.
        first = isqrt((1000*m-1)//(9*4745))+1
        last = isqrt((1000*m)//(9*4670))
    else:
        first, last = isqrt(m//45), 3400
    for p in range(first, last+1):
        if not isprime(p):
            continue
        N = max(5, next(i for i in range(2, p) if nonsquare(i, p)))
        if 264*N > p-4:
            continue
        for d in range(17):
            Q = 9*p-d
            # Invert the two intervals for m. The odd integer j is 2V+1.
            t = 2*Q-1
            j = max((28*p+2)//3, (4*m+2*p+t-1)//t) | 1
            if j <= min(19*p//2, (4*m+10*p)//t):
                return "A", p, d, j//2
            t = 15*Q+5
            j = max((48*p+4)//5, (30*m+171*p+t-1)//t) | 1
            if j <= min(10*p, (30*m+195*p)//t):
                return "B", p, d, j//2
    raise ArithmeticError("Parameter search failed")


def build(m, row):
    A = set()
    if row[0] == "initial":
        A.update(range(min(m, 36)))
        j = 1
        while 36*j-j*j//80 < m:
            A.add(36*j-j*j//80)
            j += 1
        return A
    if row[0] in ("A", "B"):
        region, p, d, V = row
        a = coefficients(p, True)
        b = ((p+1)//4)*pow(2*a[0], -1, p) % p
        j = 2*V+1
        B = (9*p-d)*j-2*m
        # Gamma, radii and all endpoints scaled by 48p.
        G = 6*(2*B-j+2*p) if region == "A" else 4*(3*B-21*p+j)
        radii = (72*p, 24*p+6*j, 12*j-24*p, 12*j-24*p)
        for i, digits in enumerate(DIGITS):
            inv = pow(a[i], -1, p)
            radius = radii[i]
            for x0 in range(p):
                f = inv*(x0-b*i)**2 % p
                for e in digits:
                    x = x0+p*e
                    center = 1+i*G-24*x
                    low = (center-radius-48*f)//(48*p)+1
                    high = (center+radius-48*f-1)//(48*p)
                    for t in range(low, high+1):
                        y = f+t*p
                        if i < 2 or abs(48*y-center) > radius-48*p:
                            A.add((y-V*x) % m)
        return A

    _, p, U, b, shift = row
    a = coefficients(p, False)
    Q, P = 9*p, 9*p*p
    w = [4*(U-P), 4*P+2*U, 12*P, 12*P]
    for i, digits in enumerate(DIGITS):
        inv = pow(a[i], -1, p)
        for x in range(p):
            f = inv*(x-b*i)**2 % p
            for e in digits:
                r = ((Q-1)//2*(x+p*(e-2)+Q*f)+shift) % P
                for y in range(r-2*P, 2*P, P):
                    t = abs(8*y-1)
                    if t < w[i] and (i < 2 or t > 4*P):
                        A.add((y+3*P//2) % m)
    return A


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("m", type=int)
    parser.add_argument("--output", type=Path, help="write sorted elements, one per line")
    parser.add_argument("--parameters", action="store_true", help="choose parameters only")
    parser.add_argument("--target", type=int, help="count representations of one residue")
    parser.add_argument("--check", action="store_true", help="count all ordered pairs")
    args = parser.parse_args()
    m = args.m
    row = parameters(m)
    print("m", m, "parameters", *row)
    if args.parameters:
        return
    A = build(m, row)
    print("size", len(A))
    if args.target is not None:
        t = args.target % m
        print("r", t, sum((t-x) % m in A for x in A))
    if args.check:
        counts = bytearray(m)
        for x in A:
            for y in A:
                counts[(x+y) % m] += 1
        low, high = min(counts), max(counts)
        if low < 1 or high > 60:
            raise ArithmeticError((low, high))
        print("PASS min", low, "max", high)
    if args.output:
        with args.output.open("x", encoding="ascii") as f:
            for x in sorted(A):
                print(x, file=f)


if __name__ == "__main__":
    main()

