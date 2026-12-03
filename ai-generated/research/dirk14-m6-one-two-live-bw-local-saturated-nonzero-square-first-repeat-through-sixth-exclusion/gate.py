#!/usr/bin/env python3
"""Two exact arithmetic replays for the first-repeat-six chronological laws."""
from fractions import Fraction as Q
from math import prod
from sys import argv
assert argv[1:] in ([],['direct'])
direct=bool(argv[1:])
def ev(a,x):
    z=Q(0)
    for c in reversed(a): z=z*x+c
    return z
def interp(ts,ys):
    n=len(ts);a=[[t**k for k in range(n)]+[v] for t,v in zip(ts,ys)]
    for i in range(n):
        j=next(j for j in range(i,n) if a[j][i])
        a[i],a[j]=a[j],a[i];p=a[i][i];a[i]=[c/p for c in a[i]]
        for j in range(n):
            if i!=j:
                s=a[j][i];a[j]=[x-s*y for x,y in zip(a[j],a[i])]
    return [row[-1] for row in a]
for e in (0,1):
    for seq in ((-4,2,6,1,3,9),(1,-3,7,4,6,2),(-5,-2,-1,2,3,7)):
        ts=list(map(Q,seq[:6-e]));old=ts[:-1];v=ts[-1];z=old[0]
        H=lambda x:prod(x-y for y in old)
        rho=lambda t:(t*t+1)/(t*t+3)
        d=lambda t:prod(t-y for y in ts if y!=t)
        k,cv,dr=Q(2),Q(3,5),Q(-8,3)
        D=cv*rho(v)*v**e*H(v);B=dr*z**(1-e)/rho(z)
        for q in ([Q(1)],[Q(9),Q(-3),Q(2,5)]):
            oldvals=[rho(t)*t**(e-1)*ev(q,t) for t in old]
            if direct:
                pol=interp(old,oldvals)
                S=lambda x:ev(pol,x)+H(x)*(x+3)
            else:
                S=lambda x:sum(y*prod((x-t)/(u-t) for t in old if u!=t) for u,y in zip(old,oldvals))+H(x)*(x+3)
            base=sum(t**(1-e)*S(t)/(rho(t)*prod(t-y for y in old if y!=t)) for t in old)
            left=k*base+cv*(v*S(v)-rho(v)*v**e*ev(q,v))+dr*ev(q,z)
            right=sum(t*S(t)/(rho(t)*t**e*d(t))*(k*(t-v)+D) for t in ts)+B*S(z)
            assert left==right
            assert D==cv*rho(v)*v**e*d(v)
            # The repeated class retains a different signed amplitude, so neither
            # its input factor nor its discrepancy is a pooled ordinary mass.
            raw_beta,late_rho=Q(-3,4),rho(z)/2
            assert (raw_beta*(z*S(z)-late_rho*z**e*ev(q,z))==
                    raw_beta*(1-late_rho/rho(z))*z*S(z)!=0)
print("Both e=0 and e=1: six signed physical tap fixtures with an actual differing repeated amplitude.")
for z,v,D,L,K in ((Q(2),Q(-3),Q(0),Q(13,5),Q(1)),(Q(5),Q(7),Q(5),Q(-1),Q(2)),(Q(-3),Q(2),Q(1),Q(4),Q(3,4))):
    p=lambda X:L*X*X+K*X-1
    q=lambda X:v-D*X
    P=lambda X:z*X*q(X)*p(X+1)-(X+1)*q(X+1)*(v*p(X)+q(X))
    if direct:
        out=interp(list(map(Q,range(2,7))),[P(X) for X in range(2,7)])
        assert ev(out,0)==P(0) and ev(out,-1)==P(-1)
    assert p(0)/q(0)==-1/v
    for X in map(Q,range(2,7)):
        # Both sides of clearing the ratio of the paid adjacent moments.
        m=lambda a:z**(a+1)/(a+1)
        assert P(X)*m(X-1)==(X+1)*(
              q(X)*p(X+1)*m(X)-q(X+1)*(v*p(X)+q(X))*m(X-1))
print("Fresh next event: degree-four shift cross-products, including zero and nonzero actual next diagonals.")
for r,s in ((Q(-2),Q(0)),(Q(2),Q(1)),(Q(-1),Q(2)),(Q(3,5),Q(-8,3))):
    f=lambda X:r**X*(1-s*X)
    g=lambda X:(f(X+2)-2*f(X+1)+f(X))/r**X
    a=(r-1)**2-s*(2*r*r-2*r)
    b=-s*(r-1)**2
    if direct: assert interp([Q(2),Q(5)],[g(2),g(5)])==[a,b]
    else: assert all(g(X)==a+b*X for X in range(2,6))
    assert (a!=0 or b!=0)
for A,D,B in ((Q(1),Q(2),Q(0)),(Q(3,4),Q(0),Q(1)),(Q(5),Q(3),Q(7))):
    f=lambda X:(X-1)-A*X*(X-1)-D*X*X-B*X*X*(X-1)
    if direct: assert interp(list(map(Q,range(3,7))),[f(X) for X in range(3,7)])[0]==-1
    else: assert f(0)==-1
print("Repeated or inverse-zero next event: exact finite differences and forbidden constant, without sign assumptions.")

