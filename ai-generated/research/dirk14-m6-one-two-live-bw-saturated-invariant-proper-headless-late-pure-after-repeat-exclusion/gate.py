#!/usr/bin/env python3
"""Exact late pure cardinal at a proper nonweighted value."""
from fractions import Fraction as F
from itertools import product
from math import prod
from sys import argv
direct = len(argv) == 2 and argv[1] == "direct"
assert len(argv) == 1 or direct


def ev(points, x):
    # Independent Newton interpolant at the given distinct points.
    ts, f = map(list,zip(*points))
    for k in range(1,len(ts)):
        for j in range(len(ts)-1,k-1,-1):
            f[j]=(f[j]-f[j-1])/(ts[j]-ts[j-k])
    v=f[-1]
    for j in range(len(ts)-2,-1,-1):
        v=v*(x-ts[j])+f[j]
    return v


for r,e in product((6,7),(0,1)):
    n=r-1-e
    ts=list(map(F,(-2,-1,2,4,5,7)[:n]))
    pi=F(3)
    v=ts[-1]
    data=[(t,F(t**(3-e)+t*t+5)) for t in ts]
    R=F(-7,11)
    delta=F(4,13)
    if direct:
        qpi=ev(data,pi)
        qv=ev(data,v)
        divdiff=[ev([(s,F(s==t)) for s in ts],pi) for t in ts]
        Hpi=prod(pi-t for t in ts)
        assert sum(d*y for d,(_,y) in zip(divdiff,data))==qpi
    else:
        Kp=lambda t:prod(t-s for s in ts if s!=t)
        C=lambda t:pseudo/(pi-t)/Kp(t)
        pseudo=prod(pi-t for t in ts)
        qpi=sum(C(t)*y for t,y in data)
        qv=sum(F(t==v)*y for t,y in data)
        Hpi=pseudo
        divdiff=[C(t) for t in ts]
    # Add a nonzero literal tap to the fitted high-pure evaluation.
    fit=[(t,delta*y+R*qv) for t,y in data]
    if direct:
        assert ev(fit,pi)==delta*qpi+R*qv
        cauchy=-(ev(fit,pi)-delta*qpi)/Hpi
    else:
        cauchy=sum((z-delta*y)/((t-pi)*Kp(t)) for (t,y),(_,z) in zip(data,fit))
    assert cauchy==-R*qv/Hpi and cauchy!=0
    print(f"Repeat {r}, earlier unit {e}: {n} original weighted cardinals and nonzero separate pure tap.")

for pure,v,d,A,B,L in product((F(3),F(-2,3)),(F(-1),F(2,5)),
                              (F(0),F(1,7)),(F(0),F(-7,11)),
                              (F(0),F(5,9)),(F(0),F(4,13))):
    if direct:
        P=lambda x:(L*x*x+A*x-1)*(x+1)+B*v*x*x
    else:
        P=lambda x:L*x**3+(L+A+B*v)*x*x+(A-1)*x-1
    Q=lambda x:(pure-d*x)*(x+1)
    assert pure*P(0)+Q(0)==0
    def Rq(x):
        if direct and x:
            return (pure*P(x)+Q(x))/x
        return pure*L*x*x+(pure*(L+A+B*v)-d)*x+pure*A-d
    values=[v*(pure-d*x)*P(x+1)-Q(x+1)*Rq(x) for x in range(-2,6)]
    for x in range(-2,6):
        assert (x+1)*(v*(pure-d*x)*P(x+1)-Q(x+1)*Rq(x))*x == (
                 v*x*Q(x)*P(x+1)-(x+1)*Q(x+1)*(pure*P(x)+Q(x)))
    for k in range(5):
        values=[y-x for x,y in zip(values,values[1:])]
    assert values==[0,0,0]
print("Padded degree-four shift, quotient by X, and both actual pure-diagonal regimes verified.")
