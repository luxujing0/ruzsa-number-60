"""Rebuild all sample sets using rational endpoints and check extrema."""
from fractions import Fraction as F
from math import floor, ceil
from pathlib import Path
import csv

for line in Path(__file__).with_name('lattice.txt').read_text(encoding="utf-8-sig").splitlines()[1:-1]:
    p,d,V,m,n,*tail=map(int,line.split())
    a=tail[:4]
    b,labelled,size,low,tmin,high,tmax=tail[4:11]
    g=F(2*V+1,2*p)
    H=(9*p-d)*g-F(m,p)
    if F(14,3)<=g<=F(19,4):
        gamma=(H-(g-1)/2)/2
        valid=F(1,2)<=gamma<=F(3,2)
    else:
        gamma=(H-F(7,2)+g/3)/2
        valid=F(24,5)<=g<=5 and F(11,10)<=gamma<=F(3,2)
    if not valid:
        raise ArithmeticError("invalid parameter set")
    count=0
    A=set()
    for i,digits in enumerate(((0,1,2),(4,5,6),(8,11),(12,15))):
        radius=(F(3),1+g/2,g-1,g-1)[i]/2
        center=F(1,48*p)+i*gamma
        lo,hi=center-radius,center+radius
        intervals=[(lo,hi)] if i<2 else [(lo,lo+1),(hi-1,hi)]
        for x0 in range(p):
            f=(x0-b*i)**2*pow(a[i],-1,p)%p
            for e in digits:
                x=x0+p*e
                s=F(2*f+x,2*p)
                for l,r in intervals:
                    for j in range(floor(l-s)+1,ceil(r-s)):
                        A.add((f+p*j-V*x)%m)
                        count+=1
    measured=(count,len(A),sum((tmin-x)%m in A for x in A),sum((tmax-x)%m in A for x in A))
    if measured!=(labelled,size,low,high):
        raise ArithmeticError((m,measured))
    print('PASS',m,measured)

# Verify the 30 unordered off-diagonal pairs giving the last maximum.
if (m,tmax,high)!=(119746461,19076647,60):
    raise ArithmeticError("unexpected final example")
pairs=[(x,(tmax-x)%m,x+(tmax-x)%m,m,tmax) for x in sorted(A)
       if (tmax-x)%m in A and x<=(tmax-x)%m]
with Path(__file__).with_name("pairs.csv").open(encoding="ascii") as file:
    data=list(csv.reader(file))
if pairs!=[tuple(map(int,row)) for row in data[1:]] or len(pairs)!=30:
    raise ArithmeticError("example pair list differs")
print("PASS pairs.csv",m,tmax,len(pairs),"unordered pairs")
