#!/usr/bin/env python3
"""Exact fixed-clock twelve-site / three-copy DIRK12 arithmetic certificate."""
from fractions import Fraction as Q
from itertools import combinations
from functools import lru_cache
from math import factorial, gcd, isqrt, lcm, prod

d,g,k,r,z,u,m=map(Q,("1/18","1/6","1/4","1/3","1/2","2/3","5/6"))
C=(d,g,k,r,z,u,m)
BASE=(Q(0),*C,Q(1))
FAC=factorial(12)

def off(n):
    n=abs(n)
    while (a:=gcd(n,FAC))>1 and n:n//=a
    return n
def paid(a):return off(a.denominator)==1
def unit(a):return paid(a) and off(a.numerator)==1
def smul(a,p):return tuple(a*x for x in p)
def mul(a,b):
    c=[Q(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[i+j]+=x*y
    return tuple(c)
def roots(z):
    c=(Q(1),)
    for t in z:c=mul(c,(-t,Q(1)))
    return c
def val(p,t):
    s=Q(0)
    for x in reversed(p):s=t*s+x
    return s
def I(p):return sum(a/Q(i+1) for i,a in enumerate(p))
def J(p):return (Q(0),)+tuple(a/Q(i+1) for i,a in enumerate(p))
def ypow(n):return roots((Q(1),)*n) if n%2==0 else smul(-1,roots((Q(1),)*n))
Y=(Q(1),Q(-1))
B0=roots(BASE[:-1])
B=mul(B0,(-Q(1),Q(1)))
assert roots(BASE)==B
assert tuple(I(mul(B,ypow(i))) for i in range(3))==(Q(-5,279936),Q(-5,6158592),0)
assert unit(I(mul(B,Y))) and I(B)/I(mul(B,Y))==22
assert not I(mul(B0,ypow(3)))

DELTA={}
for a in C:
    p=roots(c for c in C if c!=a)
    D=prod(a-c for c in C if c!=a)
    DELTA[a]=-I(mul(mul((Q(0),Q(1)),ypow(3)),p))/(6*a*D)
assert set(a for a in C if unit(DELTA[a]))=={d,g,k,m}
for j in range(1,9):
    assert sum(a**j*v for a,v in DELTA.items())==-I((Q(0),)*j+ypow(3))/6

# The two true top reads give T on the head rule P(X)=P_Y(1-X).
def gate(a,b,P_y):
    f=roots(tuple(x for x in BASE[:-1] if x not in (a,b)))
    P_x=[Q(0)]*len(P_y)
    for i,h in enumerate(P_y):
        for j,q in enumerate(ypow(i)):P_x[j]+=h*q
    xi={}
    for x in (a,b):
        R=roots(q for q in BASE[:-1] if q!=x)
        xi[x]=I(mul(R,P_x))/prod(x-q for q in BASE[:-1] if q!=x)
    beta=(xi[b]/DELTA[b]-xi[a]/DELTA[a])/(b-a)
    Jh=[Q(0)]*(len(P_y)+1)
    for i,h in enumerate(J(P_y)):
        for j,q in enumerate(ypow(i)):Jh[j]+=h*q
    q4=I(mul(f,Jh))-I(mul(mul(f,Y),P_x))/4
    assert I(mul(mul(f,Y),P_x))==sum(val(f,x)*(1-x)*xi[x] for x in (a,b))
    qU=-I(mul(f,ypow(5)))/120
    return q4-beta*qU

@lru_cache(None)
def divisors(N):
    small=[i for i in range(1,isqrt(N)+1) if N%i==0]
    return tuple(sorted(set(small+[N//i for i in small])))

def forms(L):
    # Each quadruple: coefficients, allowed outside part, bound for the bounded case.
    F=[(1,0,1),(0,1,off(L.denominator))]
    for c in BASE[:-1]:
        z=1/(1-c); v=L-22-z
        assert v and gcd(off(z.denominator),off(L.denominator))==1
        F.append((z.denominator,-z.numerator,off(v.numerator)))
    R=[]
    for a,b,M in F:
        vals=[abs(a*d-b*c) for c,d,_ in F if a*d-b*c]
        R.append((a,b,M,M*lcm(*(v//off(v) for v in vals))))
    return R

def possible(F,Ix):
    Qs=set()
    for (a,b,_,M),(c,d,_,N) in combinations(Ix,2):
        d0=a*d-b*c
        vals=[i*s for i in divisors(M) for s in (-1,1)]
        wts=[j*s for j in divisors(N) for s in (-1,1)]
        for x in vals:
            for y in wts:
                nz,ez=d*x-b*y,a*y-c*x
                if nz%d0 or ez%d0:continue
                n,e=nz//d0,ez//d0
                if e<=0 or not n or gcd(n,e)!=1:continue
                if any(not (v:=off(a*n+b*e)) or A%v for a,b,A,_ in F):continue
                Qs.add(Q(n,e))
    return Qs

def scalar(h):
    H=(*BASE,*h)
    assert len(H)==len(set(H))==12
    P={x:I(roots(t for t in H if t!=x))/prod(x-t for t in H if t!=x) for x in H}
    assert all(sum(w*x**i for x,w in P.items())==Q(1,i+1) for i in range(12))
    return P

def main():
    counts=[];triples=[]
    for a,b in combinations((g,k,d,m),2):
        e=[gate(a,b,(Q(0),)*j+(Q(1),)) for j in (1,2,3,4)]
        assert e[1] and not e[2] and not e[3]
        L=e[0]/e[1]
        F=forms(L)
        H=sorted(F,key=lambda f:len(divisors(f[-1])))
        cand=possible(F,H[:7])
        assert cand==possible(F,H[-7:])
        vals=", ".join(map(str,sorted(cand)))
        counts.append(len(cand))
        print("first two",str(a),str(b),"reciprocal sum",L)
        print("possible reciprocal clocks:",vals)
        for x,y in combinations(sorted(cand),2):
            w=L-x-y
            if w<=y or w not in cand:continue
            h=tuple(1-1/t for t in (x,y,w))
            assert all(map(paid,h))
            weights=scalar(h)
            assert not all(map(paid,weights.values()))
            print("only viable-sum triple:",str(x),str(y),str(w))
            print("proper heads:",", ".join(map(str,h)))
            print("terminal weight and its unpaid denominator part:",weights[1],off(weights[1].denominator))
            triples.append((a,b,x,y,w,weights[1]))
    assert counts==[16,17,13,14,12,14]
    assert triples==[(d,m,Q(-15,2),Q(4),Q(18),Q(37361,2356200))]
    print("No factorial-paid scalar weights meet the six true mixed top gates.")

if __name__=="__main__":
    main()
