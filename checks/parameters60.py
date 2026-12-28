"""Exact parameter certificate for the bound 60. Python 3.9+, standard library."""
from math import isqrt


def require(condition):
    if not condition:
        raise ArithmeticError("parameter check failed")


def circles():
    # The intervals for 2B are considered modulo 18. Scale by 1000.
    for a in range(4670, 4745):
        intervals = []
        for d in range(17):
            low = 1000+(2*d+1)*(a+5)
            high = 5000+(2*d+1)*a
            require(0 < low <= high < 162000)
            for j in range(10):
                intervals.append((low-18000*j, high-18000*j))
        end = 0
        for left, right in sorted(intervals):
            if left > end:
                break
            end = max(end, right)
        require(end >= 18000)
    print("75 parameter bands covered modulo 18")


def primes(end):
    sieve = bytearray([1])*(end+1)
    for i in range(2, isqrt(end)+1):
        if sieve[i]:
            sieve[i*i::i] = bytes((end-i*i)//i+1)
    return [p for p in range(101, end+1) if sieve[p]]


def eligible(p):
    n = 2
    while n < p and pow(n, (p-1)//2, p) == 1:
        n += 1
    require(n < p and pow(n, (p-1)//2, p) == p-1)
    return 264*max(5, n) <= p-4


def chain():
    ps = [p for p in primes(410000) if p >= 3299 and eligible(p)]
    require(ps[0] == 3299 and ps[-1] >= 396738)
    slacks = [4745*p*p-4670*q*q for p, q in zip(ps, ps[1:])]
    require(min(slacks) >= 0)
    print("prime chain:", ps[0], ps[-1], "primes:", len(ps))
    print("minimum overlap numerator:", min(slacks))
    return (9*4670*ps[0]**2+999)//1000


def intervals(p, d):
    Q = 9*p-d
    # j=2V+1 and g=j/(2p). Each record is [left,right] in m.
    # A: 28p/3 <= j <= 19p/2.
    for j in range(((28*p+2)//3) | 1, 19*p//2+1, 2):
        t = (2*Q-1)*j
        yield (t-10*p+3)//4, (t-2*p)//4
    # B: 48p/5 <= j <= 10p.
    for j in range(((48*p+4)//5) | 1, 10*p+1, 2):
        t = (15*Q+5)*j
        yield (t-195*p+29)//30, (t-171*p)//30


def middle(stop):
    start = 100000001
    records = []
    for p in primes(3400):
        if 45*p*p < start or not eligible(p):
            continue
        for d in range(17):
            for left, right in intervals(p, d):
                if left <= stop and right >= start:
                    require(0 < left <= right < 2**32)
                    # Store the two endpoints in one sortable Python integer.
                    records.append((left << 32) | right)
    records.sort()
    end = start-1
    for rec in records:
        left, right = rec >> 32, rec & (2**32-1)
        require(left <= end+1)
        end = max(end, right)
    require(end >= stop)
    print("intervals:", len(records), "covered:", start, end, "needed through:", stop)


if __name__ == "__main__":
    circles()
    middle(chain())
    print("PASS")
