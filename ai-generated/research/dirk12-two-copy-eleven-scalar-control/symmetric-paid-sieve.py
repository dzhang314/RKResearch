#!/usr/bin/env python3
"""Search symmetric eleven-site scalar rules with paid degree-eight six-site offsets."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from functools import lru_cache
from math import isqrt,gcd,comb,prod,factorial
from collections import Counter, defaultdict
from pathlib import Path

FAC=factorial(12)
def off(n):
    n=abs(n)
    while n and (a:=gcd(n,FAC))>1:n//=a
    return n
def paid(x):return off(x.denominator)==1
def unit(x):return paid(x) and off(x.numerator)==1
def roots(xs):
    p=[Q(1)]
    for a in xs:p=[u-a*v for u,v in zip([Q(0)]+p,p+[Q(0)],strict=True)]
    return p
def I(p,j=0):return sum(a/Q(i+j+1) for i,a in enumerate(p))
def ID(p,j=0):return -sum((-1)**v*comb(3,v)*I(p,j+v+1) for v in range(4))/6

def residues(p):
    m1=[pow(i+1,-1,p) for i in range(12)]
    mD=[-sum((-1)**j*comb(3,j)*pow(i+j+2,-1,p) for j in range(4))*pow(6,-1,p)%p for i in range(8)]
    def p_mod(xs):
        p0=[1]
        for x in xs:p0=[(u-x*v)%p for u,v in zip([0]+p0,p0+[0],strict=True)]
        return p0
    @lru_cache(None)
    def scalar(xs):
        f=p_mod(xs)
        return all(sum(v*m for v,m in zip(f,m1[j:]))%p==0 for j in range(12-len(xs)))
    @lru_cache(None)
    def offset(xs):
        f=p_mod(xs)
        return all(sum(v*m for v,m in zip(f,mD[j:]))%p==0 for j in range(8-len(xs)))
    div2=pow(2,-1,p)
    x=lambda s:(1+s)*div2%p
    pairs=set(); tt=set()
    ss=list(combinations_with_replacement(range(p),3))
    for r in range(p):
        base={x(r),x(-r),x(0)}
        for t in ss:
            body=base|{x(g) for g in t}
            if not offset(tuple(sorted(body-{0}))):continue
            sup=tuple(sorted(body|{x(-g) for g in t}|{0,1}))
            if not scalar(sup):continue
            pairs.update((r,s) for s in t)
            tt.add((r,tuple(t)))
    return pairs,tt

def msum(r,s):
    q=r*r
    A=33*q*q-30*q+5; B=A+2*q; D=11*(3*q-1)**2
    sigma0=-s*s+(A*s+2*B)/D
    sigma1=s**3+(A-4*q*s)/D
    if not sigma0:return None, sigma1
    sigma=-sigma1/sigma0
    T=(A*sigma-4*q)/D
    Sb=sigma-s
    pi=T-s*Sb
    if not all(map(paid,(sigma,T,Sb,pi))):return None,None
    z=Sb**2-4*pi
    if z<0:return None,None
    R=isqrt(z.numerator);S=isqrt(z.denominator)
    if R*R!=z.numerator or S*S!=z.denominator:return None,None
    return ((Sb-Q(R,S))/2,(Sb+Q(R,S))/2),Q(0)

def scalar_weights(C,h):
    S=tuple(sorted((Q(0),Q(1),*C,*h)))
    assert len(S)==len(set(S))==11 and tuple(1-a for a in reversed(S))==S
    return {a:I(roots(x for x in S if x!=a))/prod(a-x for x in S if x!=a) for a in S}
def offs(C):
    D={a:ID(roots(x for x in C if x!=a))/(a*prod(a-x for x in C if x!=a)) for a in C}
    assert all(sum(x**j*v for x,v in D.items())==ID((Q(1),),j-1) for j in range(1,9))
    return D

def go(H=90):
    pp=(13,17,19,23,29,31)
    states=[residues(p) for p in pp]
    print('exact necessary modular pair counts and arrays',[(p,len(v[0]),len(v[1])) for p,v in zip(pp,states)],flush=True)
    print('F13 centred triples',sorted(states[0][1]),flush=True)
    N=tuple(sorted({Q(n,d) for d in range(1,H+1) if off(d)==1 for n in range(-min(3*d,H),min(3*d,H)+1)
                    if gcd(n,d)==1 and n not in (0,d,-d)}))
    print('clock seed sizes',H,len(N),flush=True)
    def mod(t,p):return t.numerator*pow(t.denominator,-1,p)%p
    buckets=defaultdict(list)
    shifts=[]; s_allowed=[]
    for al,_ in states:
        v=defaultdict(set)
        for a,b in al:v[a].add(b)
        shifts.append(v); s_allowed.append(set(b for _,b in al))
    Bs=[]
    for s in N:
        cr=tuple(mod(s,p) for p in pp)
        if all(v in A for v,A in zip(cr,s_allowed)):buckets[cr].append(s)
        if s>0 and all(v in D for v,D in zip(cr,shifts)):Bs.append((s,cr))
    print('modular B seeds',len(Bs),'S buckets',len(buckets),flush=True)
    seen=set();cnt=Counter(); W=[]
    for r,cr in Bs:
        z=(D[a] for a,D in zip(cr,shifts))
        for s in (u for t in product(*z) for u in buckets.get(t,())):
            if abs(s)==r:continue
            cnt['modular seed pairs']+=1
            v,c=msum(r,s)
            if v is None:
                if c==0:cnt['singular equations']+=1
                continue
            a,b=v
            if not (paid(a) and paid(b)):continue
            rrr=(r,s,a,b)
            if len(set(map(abs,rrr)))!=4 or any(abs(t) in (0,1) for t in rrr):continue
            ts=tuple(sorted((s,a,b)))
            if (r,ts) in seen:continue
            seen.add((r,ts))
            cnt['rational paid coordinates']+=1
            C=tuple(sorted(((1+x)/2 for x in (0,r,-r,*ts))))
            h=tuple(sorted(((1-x)/2 for x in ts)))
            D=offs(C)
            w=scalar_weights(C,h)
            assert all(sum(a*x**j for x,a in w.items())==Q(1,j+1) for j in range(12))
            gg=tuple(sorted(set(off(t.denominator) for t in D.values() if not paid(t))))
            hh=tuple(sorted(set(off(t.denominator) for t in w.values() if not paid(t))))
            print('split body',r,ts,'unpaid offsets',gg,'unpaid scalar',hh,flush=True)
            if gg or hh:continue
            cnt['all weights paid']+=1
            print('PAID 11-SITE BODY+SCALAR',C,h,'θ=',w[1],flush=True)
            W.append((C,h))
    print('counts',cnt,'actual paid configurations',W,flush=True)

if __name__=='__main__':
    from sys import argv
    go(int(argv[1]) if len(argv)>1 else 90)
