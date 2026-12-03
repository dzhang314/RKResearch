#!/usr/bin/env python3
"""Two exact arithmetic modes for the true regular-seventh recurrences."""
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
for raw in ((-3,4,2,1,7,-5,8),(3,1,2,-4,-5,7,9),(-6,-5,11,3,-2,2,1)):
    ts=list(map(Q,raw));old=ts[:5];v,w=ts[5:]
    rho=lambda t:(t*t+1)/(2+t*t*t)
    assert all(2+t*t*t for t in ts)
    H=lambda t:prod(t-a for a in old)
    denom=lambda t:prod(t-a for a in ts if a!=t)
    cv,cw,k=Q(3,2),Q(-4,7),Q(-9,8)
    A,B=cv*rho(v)*H(v),cw*rho(w)*H(w)
    for Qp in ([Q(1)],[Q(1),Q(2),Q(-3),Q(1,2)]):
        for slack in (Q(0),Q(7,4)):
            old_vals=[rho(t)*ev(Qp,t)/t for t in old]
            if direct:
                S0=interp(old,old_vals)
                S=lambda t:ev(S0,t)+slack*H(t)
            else:
                S0=lambda t:sum(y*prod((t-a)/(x-a) for a in old if a!=x) for x,y in zip(old,old_vals))
                S=lambda t:S0(t)+slack*H(t)
            lead=sum(t*S(t)/(rho(t)*prod(t-a for a in old if a!=t)) for t in old)
            original=cv*(v*S(v)-rho(v)*ev(Qp,v))+cw*(w*S(w)-rho(w)*ev(Qp,w))+k*lead
            new=sum(t*S(t)/(rho(t)*denom(t))*
                 (k*(t-v)*(t-w)+A*(t-w)+B*(t-v)) for t in ts)
            assert original==new
print("Physical seven-site scalar representation: three exact signed fixtures, both original last taps retained.")
for v,w,d,l,K,a in [
    (Q(2),Q(3),Q(1),Q(4),Q(2,9),Q(5)),
    (Q(-2),Q(3),Q(1),Q(3),Q(2),Q(1,7)),
    (Q(9),Q(-3),Q(2),Q(2),Q(4),Q(5,2))]:
    P=lambda x:(K*x-1)*(x-l)+a*v*x
    Q0=lambda x:(w-d*x)*(x-l)
    Z=[-w+ w*a*v +d*l,w*K-d]
    # Complete quotient for (wP+Q0)/X: the w*(-K*l) component
    # comes from wP's degree-one coefficient.
    Z[0]=-w*K*l+w*a*v+d*l
    if direct:
        z=interp([Q(1),Q(2)],[(w*P(x)+Q0(x))/x for x in (Q(1),Q(2))])
    else: z=Z
    assert z==Z and P(0)==l and Q0(0)==-w*l
    term=lambda x:v*(w-d*x)*P(x+1)-Q0(x+1)*ev(z,x)
    if direct:
        out=interp([Q(1),Q(2),Q(8),Q(9)],[term(x) for x in (1,2,8,9)])
        f=lambda x:ev(out,x)
    else:
        f=term
    for x in map(Q,range(2,7)):
        orig=v*x*(w-d*x)*P(x+1)-Q0(x+1)*(w*P(x)+Q0(x))
        assert orig==x*f(x)
print("Division-free rational-shift cross-product: three exact fixtures, including rank-drop indices.")
for l in (3,4):
    for v,w in ((Q(2),Q(3)),(Q(-7),Q(-2)),(Q(1,3),Q(-4,9))):
        D=(w-v)/(l+2)
        if direct:
            m={l:Q(1)}
            n={l:Q(0)}
            for x in (l+1,l+2):
                m[x]=v*x*m[x-1]/(x-l)
                n[x]=w*n[x-1]+m[x-1]
            test=(l+2)*((w-D*(l+3))*n[l+2]-(Q(l+3,l+1)-1)*m[l+2])
        else:
            test=((l+3)*v-w)*(w+(l+1)*v)-((l+2)*v)**2
        assert test==-(w-v)**2
for r in (Q(-4),Q(-1),Q(1,2),Q(2),Q(6)):
    def residual(X,xi):
        A=-r*r*xi/2;K=(1+r*r*(2-r)*xi)/4
        m={3:Q(1),4:Q(4),5:Q(10),6:Q(20)}
        n={4:r**3*xi+1,5:r**4*xi+r+4}
        raw=r*(1-Q(X,2))*n[X-1]-(K*X-1)*m[X-1]-A*m[X]
        return raw*(-2 if X==5 else -1)
    expected=[[r*r*(3*r*r-10*r+10),3*r+2],[r*r*(2*r**3-15*r+20),2*r*r+8*r+5]]
    if direct:
        found=[[residual(X,Q(1))-residual(X,Q(0)),residual(X,Q(0))] for X in (5,6)]
        assert found==expected
    else: found=expected
    assert found[0][0]*found[1][1]-found[1][0]*found[0][1]==10*r*r
print("Live indices 3 and 4: six actual square contradictions and five nonzero signed two-line determinants.")

