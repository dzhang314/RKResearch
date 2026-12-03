#!/usr/bin/env python3
"""Two exact arithmetic replays for the first-repeat-seven chronological laws."""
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
fixtures=((-4,2,6,1,3,9,13),(1,-3,7,4,6,2,9),(-5,-2,-1,2,3,7,12))
for e in (0,1):
    for seq in fixtures:
        ts=list(map(Q,seq[:7-e]));old=ts[:-2];v,w=ts[-2:]
        H=lambda x:prod(x-y for y in old)
        rho=lambda t:(t*t+1)/(t*t+3)
        d=lambda t:prod(t-y for y in ts if y!=t)
        k,cw=Q(2),Q(3,5)
        tap1,tap2,weight1,weight2=Q(3,7),Q(2,9),Q(-9,8),Q(1,3)
        rv1,rv2=rho(v),rho(v)*Q(7,3)
        c1=v*(tap1*weight1+tap2*weight2)
        c2=v**e*(tap1*weight1*rv1+tap2*weight2*rv2)
        A,B=c2*H(v),cw*rho(w)*w**e*H(w)
        E=c1-c2*v**(1-e)/rho(v)
        assert E!=0
        for q in ([Q(1)],[Q(9),Q(-3),Q(2,5)]):
            oldvals=[rho(t)*t**(e-1)*ev(q,t) for t in old]
            if direct:
                pol=interp(old,oldvals)
                S=lambda x:ev(pol,x)+H(x)*(x+3)
            else:
                S=lambda x:sum(y*prod((x-t)/(u-t) for t in old if u!=t) for u,y in zip(old,oldvals))+H(x)*(x+3)
            base=sum(t**(1-e)*S(t)/(rho(t)*prod(t-y for y in old if y!=t)) for t in old)
            impulse=lambda b,r:b*(v*S(v)-r*v**e*ev(q,v))
            left=k*base+tap1*impulse(weight1,rv1)+tap2*impulse(weight2,rv2)+cw*(w*S(w)-rho(w)*w**e*ev(q,w))
            right=sum(t*S(t)/(rho(t)*t**e*d(t))*(k*(t-v)*(t-w)+A*(t-w)+B*(t-v)) for t in ts)+E*S(v)
            assert left==right
            assert B==cw*rho(w)*w**e*d(w)/(w-v)
print("Both e=0 and e=1: six exact next-tap fixtures with both differing repeated amplitudes retained.")
for v,w,D,L,K,a in ((Q(2),Q(-3),Q(3),Q(13,5),Q(1),Q(9,7)),(Q(5),Q(7),Q(5),Q(-1),Q(2),Q(3)),(Q(-3),Q(2),Q(1),Q(4),Q(3,4),Q(0))):
    p=lambda X:(L*X*X+K*X-1)*(X+1)+a*v*X
    q=lambda X:(w-D*X)*(X+1)
    Z=lambda X:w*L*X*X+(w*(L+K)-D)*X+w*(K+a*v)-D
    B=lambda X:v*(w-D*X)*p(X+1)-q(X+1)*Z(X)
    if direct:
        out=interp(list(map(Q,range(2,7))),[B(X) for X in range(2,7)])
        assert ev(out,0)==B(0) and ev(out,-1)==B(-1)
    assert p(0)/q(0)==-1/w
    for X in map(Q,range(2,7)):
        assert X*Z(X)==w*p(X)+q(X)
        assert X*B(X)==v*X*(w-D*X)*p(X+1)-q(X+1)*(w*p(X)+q(X))
print("Fresh eighth event: exact degree-four shift cross-products with the added quadratic debit.")
for r,s in ((Q(-2),Q(0)),(Q(2),Q(1)),(Q(-1),Q(2)),(Q(3,5),Q(-8,3))):
    P=lambda X:(1-s*X)*(X+1)
    f=lambda X:r**X*P(X)
    g=lambda X:(f(X+3)-3*f(X+2)+3*f(X+1)-f(X))/r**X
    if direct: out=interp([Q(2),Q(3),Q(4)],[g(X) for X in (2,3,4)])
    else:
        # Symbolic expansion of (r E−1)^3 at P with E the shift.
        out=[-s*sum(c*r**j for j,c in enumerate((-1,3,-3,1))),
             sum(c*r**j*(1-s-2*s*j) for j,c in enumerate((-1,3,-3,1))),
             0]
        out=[sum(c*r**j*P(j) for j,c in enumerate((-1,3,-3,1))),out[1],out[0]]
        assert all(ev(out,X)==g(X) for X in (0,2,3,4,8))
    if s: assert out[-1]==-s*(r-1)**3!=0
    else: assert out[-1]==0 and out[1]==(r-1)**3!=0
for A,D,B,E in ((Q(1),Q(2),Q(0),Q(3)),(Q(3,4),Q(0),Q(1),Q(0)),(Q(5),Q(3),Q(7),Q(-5))):
    f=lambda X:(1-A*X)*(X-1)*(X+1)-D*X*X*(X+1)-B*X*X*(X-1)-E*X*X*(X-1)*(X+1)
    if direct: assert interp(list(map(Q,range(3,8))),[f(X) for X in range(3,8)])[0]==-1
    else: assert f(0)==-1
print("Repeated or inverse-zero eighth: exact third differences and padded forbidden constant.")

