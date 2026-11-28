#!/usr/bin/env python3
"""Complete signed-divisor clock census, once the nine old-stage gates are paid."""
from fractions import Fraction as Q
from itertools import combinations
from functools import lru_cache
from math import prod,lcm,gcd
from pathlib import Path
from collections import Counter,defaultdict
import sys,json

from tangent import strip,s_pr,ordp,poly,prim,val,prefix_general,paid

def d(a):return (3-5*a)/(5-10*a)

def pins(a):
    b=d(a); S=(5*a*a-3*a)/(2*a-1)
    P=prim(poly((0,a,b,1)))
    C0=S*S-3*S+1;C1=S*S-5*S+5
    Ca=val(P,a);Cb=val(P,b)
    assert all((k and paid(k)) for k in (C0,C1,Ca,Cb))
    W={}
    for q,r in ((Q(0),C0),(S,C0),(Q(1),C1),(S-1,C1),(a,Ca),(S-a,Ca),(b,Cb),(S-b,Cb)):
        v=strip(r.numerator)
        W[q]=gcd(W.get(q,v),v)
    P=tuple((x.denominator,-x.numerator,W[x]) for x in sorted(W))
    return ((0,1,1),)+P

@lru_cache(None)
def nd(d):
    return len(divisors(d))

def bound(knots):
    ds=tuple(a*d-b*c for (a,b,_),(c,d,_) in combinations(knots,2))
    assert all(ds)
    return prod(p**max(ordp(Q(t),p) for t in ds) for p in s_pr)

def slab(K):
    D=bound(K)
    L=[nd(D*o) for _,_,o in K]
    return sum(x*y for x,y in combinations(L,2)),D

def choose(P):
    assert len(P)>=7
    return min(((slab(K),K) for K in combinations(P,7)),key=lambda x:x[0][0])

@lru_cache(None)
def signed(x):
    return tuple(k*j for k in divisors(x) for j in (-1,1))

@lru_cache(None)
def divisors(n):
    from math import isqrt
    ans=[1]
    from itertools import chain
    for p in chain((2,),range(3,isqrt(n)+1,2)):
        if p*p>n:break
        q=1
        while n%p==0:
            n//=p;q*=p
        if q>1:
            z=p;seq=[]
            while z<=q:
                seq+= [z*d for d in ans];z*=p
            ans+=seq
    if n>1:ans += [n*d for d in ans]
    return tuple(sorted(ans))

def zroots(a,t):
    S=(5*a*a-3*a)/(2*a-1)
    u=t*(S-t)
    p=(Q(-10)*u,5*(S+u),-3*(S+1),Q(2))
    n=lcm(*(e.denominator for e in p))
    a0,a1,a2,a3=(int(e*n) for e in p)
    h=gcd(a0,a1,a2,a3)
    a0,a1,a2,a3=(e//h for e in (a0,a1,a2,a3))
    assert a0 and a3
    return tuple(sorted({Q(m,n)
       for m in signed(abs(a0)) for n in divisors(abs(a3))
       if gcd(m,n)==1 and a0*n**3+a1*m*n*n+a2*m*m*n+a3*m**3==0}))

def mini_paid(a,v):
    # In raw units the mini row directly integrates its five-donor stencil.
    if len(set((0,a,d(a),1,v)))!=5:return False
    from tangent import card
    return all(paid(val(prim(P),v)) for P in card((Q(0),a,d(a),Q(1),v)))

def census(a):
    R=(5*a*a-3*a)/(2*a-1)
    P=pins(a)
    (bound_ops,D),K=choose(P)
    seen=set();valid=[]; stats=Counter()
    if bound_ops>10000000:
        print('larger pair count',a,bound_ops,D,flush=True)
    for (a0,b0,o),(a1,b1,p) in combinations(K,2):
        det=a0*b1-b0*a1
        assert det
        for k in signed(D*o):
            for l in signed(D*p):
                n=a0*l-a1*k
                if n*det<=0 or n%det:continue
                n//=det
                if strip(n)!=1:continue
                m=b1*k-b0*l
                if m%det:continue
                m//=det
                if gcd(m,n)!=1 or (m,n) in seen:continue
                seen.add((m,n))
                t=Q(m,n);s=R-t
                if t>=s:continue
                if any(not (y:=strip(f*m+g*n)) or c%y for f,g,c in P):continue
                stats['paid-pin']+=1
                if not mini_paid(a,t) or not mini_paid(a,s):continue
                stats['mini rows paid']+=1
                for Z in zroots(a,t):
                    # Exact regular whole-copy donors and outside moment caps.
                    if Z in (0,1,t,s,2) or not all(paid(x) for x in (Z,t,s)):continue
                    if strip((R*R-3*R+1).numerator)%strip(Z.numerator):continue
                    if strip((R-1).numerator)%strip((Z-1).numerator):continue
                    if strip((Z-2).numerator)!=1:continue
                    stats['whole-copy scalar Z']+=1
                    W=prefix_general(a,Z,t,s)
                    if W is None:continue
                    C,A=W
                    if not all(paid(z*Z) for row in A for z in row) or not all(paid(z*Z) for z in C):continue
                    m=lcm(*( (z*Z).denominator for row in A for z in row))
                    ref=Z in (2*t,2*s)
                    valid.append((t,s,Z,ref,m));stats['reflected' if ref else 'asymmetric']+=1
    print('a',a,'pins',len(P),'small cap',D,'pair_limit',4*bound_ops,'primitive',len(seen),
          'counts',dict(stats),'valid',[(str(t),str(s),str(z),r,m) for t,s,z,r,m in valid],flush=True)
    return valid

if __name__=='__main__':
    A=list(map(Q,json.loads(Path('old-a-candidates.json').read_text())['a']))
    if len(sys.argv)>1:A=list(map(Q,sys.argv[1:]))
    all_rows=[]
    for a in A:
        for t,s,Z,ref,m in census(a):
            all_rows.append(dict(a=str(a),d=str(d(a)),t=str(t),s=str(s),Z=str(Z),reflected=ref,denominator=m))
    print('Raw S-paid valid prefixes',len(all_rows),'asymmetric',sum(not x['reflected'] for x in all_rows),flush=True)
    Path('old-mini-candidates.json').write_text(json.dumps(all_rows,separators=(',',':'))+'\n')
