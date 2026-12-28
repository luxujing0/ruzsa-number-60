"""Small, standalone tests for the constructor and the exhibited set.

These test the Python implementation, not the universal theorem.
"""
from fractions import Fraction as F
from pathlib import Path
import csv

from construct import build, coefficients, isprime, nonsquare, parameters

HERE = Path(__file__).resolve().parent


def check(prop, case):
    if not prop:
        raise ArithmeticError(case)


def direct(m):
    a = build(m, parameters(m))
    check(a and min(a) >= 0 and max(a) < m, m)
    counts = [0]*m
    for x in a:
        for y in a:
            counts[(x+y) % m] += 1
    check(1 <= min(counts) <= max(counts) <= 60, (m, min(counts), max(counts)))
    return len(a), min(counts), max(counts)


def validate(m):
    region, p, d, v = parameters(m)
    check(0 <= d <= 16 and isprime(p), m)
    n = next(a for a in range(2,p) if nonsquare(a,p))
    check(264*max(5,n)+4 <= p, m)
    g = F(2*v+1, 2*p)
    h = (9*p-d)*g-F(m,p)
    if region == "A":
        j = (h-(g-1)/2)/2
        check(F(14,3) <= g <= F(19,4) and F(1,2) <= j <= F(3,2), (m,g,h,j))
    else:
        j = (h-F(7,2)+g/3)/2
        check(region=="B" and F(24,5) <= g <= 5 and F(11,10) <= j <= F(3,2), (m,g,h,j))
    check((48*p*j).denominator == 1 and (48*p*j) % 2 == 0, (m,g,j))
    a = coefficients(p,True)
    check(nonsquare(a[0]*a[2],p) and not nonsquare(a[1]*a[3],p), (m,a))
    check(all((x+y)%p for x in a for y in a), (m,a))


def main():
    for m in (0,-1):
        try:
            parameters(m)
        except ValueError:
            continue
        raise AssertionError("nonpositive modulus accepted")
    for m in range(1,81):
        direct(m)
    print("PASS direct counts for m=1,...,80")
    for m in (4549,4550,6084,6085,36963,36964):
        print("PASS direct counts",m,*direct(m))
    ends = 0
    for line in (HERE/"bridge60.txt").read_text(encoding="utf-8-sig").splitlines():
        tag, *fields = line.split()
        if tag in ("fold","window"):
            p, lo, hi, _, b, shift = map(int,fields)
            for m in (lo,hi):
                check(parameters(m)==(tag,p,hi,b,shift), (tag,p,m))
                ends += 1
    check(ends==334, ends)
    print("PASS 334 row endpoint lookups")
    cutoff = 11_194_859_520_000_000_000
    starts = (100_000_001, 457_429_345, 457_432_496, 457_435_927,
              9*4745*396738**2//1000, 9*4745*409999**2//1000, cutoff,
              11_254_161_847_105_852_586)
    samples = {x+i for x in starts for i in (-1,0,1) if x+i>100_000_000}
    samples.update([119746461, 10**10, 10**14, 10**20, 10**22])
    for m in sorted(samples):
        validate(m)
    print("PASS",len(samples),"parameter checks, including above the finite cutoff")
    cases = (HERE/"lattice.txt").read_text(encoding="utf-8-sig").splitlines()[1:-1]
    for row in cases:
        p,d,v,m,n,*rest = map(int,row.split())
        reg = "A" if 2*(2*v+1)<=19*p else "B"
        a = build(m,(reg,p,d,v))
        _, _, size, low, tmin, high, tmax = rest[4:11]
        check(len(a)==size and coefficients(p,True)==rest[:4], m)
        for t, count in ((tmin,low),(tmax,high)):
            check(sum((t-x)%m in a for x in a)==count,(m,t))
    check(len(cases)==18, len(cases))
    print("PASS constructor reproduces 18 set sizes and 36 extremal counts")
    m,t = 119746461,19076647
    a = build(m,parameters(m))
    with (HERE/"pairs.csv").open(encoding="ascii") as f:
        pairs = [tuple(map(int,row[:2])) for row in list(csv.reader(f))[1:]]
    q = {(x,(t-x)%m) for x in a if (t-x)%m in a}
    check(len(a)==44969 and len(q)==60 and len(pairs)==30, "example")
    check(q==set(pairs)|{(y,x) for x,y in pairs}, "pairs")
    print("PASS 44969 distinct residues, 30 off-diagonal unordered pairs, 60 ordered pairs")


if __name__=="__main__":
    main()
