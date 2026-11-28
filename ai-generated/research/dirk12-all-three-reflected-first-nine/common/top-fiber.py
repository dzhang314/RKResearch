#!/usr/bin/env python3
"""The exact old tap determinant gives a degree<=7 last-body-node fiber."""
from fractions import Fraction as Q
from itertools import combinations
from functools import lru_cache
from collections import Counter
from pathlib import Path
from math import gcd,prod,lcm,comb
import sympy as s
import sys,json
def strip(n):
    n=abs(n)
    if not n:return 0
    for p in (2,3,5,7,11):
        while n%p==0:n//=p
    return n
def paid(x):return strip(Q(x).denominator)==1
def unit(x):return paid(x) and strip(Q(x).numerator)==1
def add(a,b):
    return tuple((a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b))))
def sc(a,w):return tuple(w*v for v in a)
def sub(a,b):return add(a,sc(b,-1))
def mul(a,b):
    out=[Q(0)]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        for j,w in enumerate(b):out[i+j]+=u*w
    return tuple(out)
def poly(xs):
    f=(Q(1),)
    for x in xs:f=mul(f,(-x,1))
    return f
def val(f,x):
    r=Q(0)
    for a in f[::-1]:r=r*x+a
    return r
def prim(f):return (Q(0),)+tuple(a/Q(i+1) for i,a in enumerate(f))
def card(xs):
    return [sc(poly(y for y in xs if y!=x),1/prod(x-y for y in xs if y!=x)) for x in xs]
@lru_cache(None)
def ym(i,j):
    if j==0:return Q(1,i+1)
    return Q(j,i+j+1)*ym(i,j-1)
def mom(f,i,j):return sum(a*ym(i+k,j) for k,a in enumerate(f))
def reduce(x,p):return x.numerator*pow(x.denominator,-1,p)%p
def mo(a,b,i):return sub(mul(a,b),i)
@lru_cache(None)
def mini(a):
    if a in (0,Q(1,2)):return None
    d=(3-5*a)/(5-10*a)
    t=(5*a*a-a-1)/(6*a-3)
    ss=2*t-1
    if not t:return None
    # These are actual old clocks with z=1. Multiply all rows by physical z.
    k=Q(1)/(2*t)
    c=tuple(k*u for u in (0,a/4,a/2,a,d,1,t,ss,2*t))
    donors=((),(0,1),(0,1,2),(0,2,3),(0,2,3,4),(0,3,4,5),
        (0,3,4,5,6),(0,3,4,5,7),(0,5,6,7,8))
    if len(set(c))!=9:return None
    M=[[Q(0)]*9 for _ in c]
    for i,J in enumerate(donors[1:],1):
        for j,L in zip(J,card(tuple(c[j] for j in J)),strict=True):
            M[i][j]=val(prim(L),c[i])
    j=(5,6,7)
    ell=tuple(M[j[l-2]][3]*M[j[l-1]][4]-M[j[l-1]][3]*M[j[l-2]][4] for l in range(3))
    if not any(ell):return None
    zeta_l=tuple(sum(e*c[i]**p for e,i in zip(ell,j)) for p in range(7))
    assert sum(e*(sum(M[i][j]*c[j]**5 for j in range(9))-c[i]**6/6) for e,i in zip(ell,j))==0
    return c,M,ell,zeta_l
def fiber(a,z,u,c0):
    oc,OM,ell,_=mini(a)
    A=poly((z,u,c0))
    # P(X) = A(X)·(X-d); all outputs in parameter d.
    def F(k,j):return (mom(A,k+1,j),-mom(A,k,j))
    def ef(k):
        return (sum(e*(x*z)**(k+1)*val(A,x*z) for e,x in zip(ell,oc[5:8],strict=True)),
              -sum(e*(x*z)**k*val(A,x*z) for e,x in zip(ell,oc[5:8],strict=True)))
    q=tuple(F(i+1,3) for i in range(4))
    H=sub(mul(q[0],q[2]),mul(q[1],q[1]))
    N=sub(mul(q[0],q[3]),mul(q[1],q[2]))
    T=sub(mul(q[1],q[3]),mul(q[2],q[2]))
    J={}
    for j in (1,2):
        J[j]=add(sub(mul(H,F(3,j)),mul(N,F(2,j))),mul(T,F(1,j)))
    n0,n1=ef(1),ef(2)
    f2,f3,f5=[sub(mul(n1,F(1,j)),mul(n0,F(2,j))) for j in (2,3,5)]
    hbeta={j:sc(sub(mul(F(1,j),q[1]),mul(F(2,j),q[0])),6) for j in (1,2)}
    return add(mul(H,sub(sc(mul(J[1],f3),10),sc(mul(J[2],f2),30))),mul(sub(mul(J[1],hbeta[2]),mul(J[2],hbeta[1])),f5)),H,N,T

def norm(a):
    D=lcm(*(x.denominator for x in a))
    h=tuple(int(x*D) for x in a)
    g=gcd(*h)
    return tuple(x//g for x in h) if g else ()
def sqrtr(d):
    from math import isqrt
    if d<=0:return None
    a,b=isqrt(d.numerator),isqrt(d.denominator)
    return Q(a,b) if a*a==d.numerator and b*b==d.denominator else None
def offsets(C):
    # Interpolation for X Delta on six nonzero, distinct body sites
    D={x:-mom(L,1,3)/(6*x) for x,L in zip(C,card(C),strict=True)}
    assert all(sum(v*x**j for x,v in D.items())==-ym(j,3)/6 for j in range(1,9))
    return D
def rroots(e):
    Z=s.Symbol('Z')
    return (Q(v) for v in s.Poly.from_list(e[::-1],Z,domain=s.ZZ).ground_roots())
gates=(17,19,23,29,31,37,41,43,47,53,59)
def modroots(f,p,ds=()):
    R=[0]*p if not ds else None
    for d in list(ds) if ds else range(p):
        v=0
        for a in f[::-1]:v=(v*d+a)%p
        if not v:yield d
def viable(f,p):
    return next(modroots(f,p),None) is not None
def run(A, clocks, r13):
    count=Counter();seen=set()
    by={r:tuple(x for x in clocks if reduce(x,13)==r) for r in range(13)}
    for a in A:
        M=mini(a)
        if M is None:continue
        clock,Am,ell,_=M
        wa=reduce(a,13)
        for ar,zr,ur,cr in r13:
            if ar!=wa:continue
            for z in by[zr]:
                if not all(paid(z*v) for row in Am for v in row) or not all(paid(z*x) for x in clock):
                    continue
                for u in by[ur]:
                    if u in tuple(x*z for x in clock):continue
                    # Actual old final interpolation, not all unused donor-gap pairs.
                    pp=tuple(clock[j]*z for j in (0,5,6,7,8))+(u,)
                    if not all(paid(val(prim(L),u)) for L in card(pp)):continue
                    for c in by[cr]:
                        count['factors']+=1
                        E,H,N,T=fiber(a,z,u,c)
                        q=norm(E)
                        if not q:
                            print('UNCONSTRAINED FIBER',a,z,u,c,flush=True)
                            count['free']+=1;continue
                        if not all(viable(q,p) for p in gates):continue
                        count['factorized']+=1
                        for d in rroots(q):
                            if not paid(d) or d in (0,1,z,u,c):continue
                            hd=val(H,d)
                            if not hd:continue
                            n,t=val(N,d)/hd,val(T,d)/hd
                            if not paid(n) or not paid(t):continue
                            r=sqrtr(n*n-4*t)
                            if r is None:continue
                            g,k=(n-r)/2,(n+r)/2
                            B=tuple(sorted((z,u,g,k,c,d)))
                            if len(set(B))!=6 or g in (0,1) or k in (0,1):continue
                            if not all(paid(x) for x in (g,k)):continue
                            if (a,z,u,g,k,*sorted((c,d))) in seen:continue
                            seen.add((a,z,u,g,k,*sorted((c,d))))
                            D=offsets(B)
                            nice=all(paid(x) for x in D.values())
                            count['paid body' if nice else 'unpaid body']+=1
                            print('PAID' if nice else 'UNPAID','a,z,u,first two,c,d',a,z,u,g,k,c,d,
                                  'unpaid offset denoms',[strip(x.denominator) for x in D.values()],flush=True)
        print(a,dict(count),file=sys.stderr,flush=True)
    print(dict(count),flush=True)

if __name__=='__main__':
    H=int(sys.argv[1]) if len(sys.argv)>1 else 8
    A=[Q(x) for x in ('4/5','1/3','1/5','3/5','2/3','-1','7/5','-2/5','1/4','3/4','2/5','5/4','8/5','-1/5')]
    A=sorted(set(A),key=lambda q:(max(abs(q.numerator),q.denominator),q))
    cand={Q(a,d) for d in range(1,H+1) if strip(d)==1 for a in range(-d,2*d+1) if a!=0 and a!=d}
    res=json.loads(Path('full-regular13.json').read_text())
    r13=sorted({(a,z,u,h) for a,z,u,g,k,c,d,i in res for h in (c,d)})
    print('old params',len(A),'node seeds',len(cand),'mod13 viable old/late residues',len(r13),flush=True)
    run(A,sorted(cand),r13)
