#!/usr/bin/env python3
"""Exact height-bounded classification using the complete coprime ideal guards."""
from fractions import Fraction as Q
from itertools import combinations
from math import gcd, factorial, prod
def mul(p,q):
    r=[Q(0)]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q):r[i+j]+=a*b
    return tuple(r)
def poly(zeros):
    p=(Q(1),)
    for y in zeros:p=mul(p,(-y,Q(1)))
    return p
def val(p,x):
    r=Q(0)
    for a in p[::-1]:r=r*x+a
    return r
def prim(p):return (Q(0),)+tuple(a/(i+1) for i,a in enumerate(p))
def integra(p):return val(prim(p),Q(1))
def card(xs):
    return tuple(tuple(a/prod(x-y for y in xs if y!=x)
              for a in poly(tuple(y for y in xs if y!=x))) for x in xs)
def unpaid(d):
    if d==0:return 0
    while (s:=gcd(d,factorial(12)))>1:d//=s
    return abs(d)
def paid(a):return unpaid(a.denominator)==1
def unit(a):return paid(a) and unpaid(a.numerator)==1

from collections import Counter,defaultdict
from functools import cache
from pathlib import Path
import json,sys

C=tuple(map(Q,('1/9','1/6','1/4','1/2','2/3','5/6','3/2')))
Base=tuple(sorted((Q(0),Q(1),*C)))
T=(4,6,9)
strip=unpaid
md=lambda a:a.numerator*pow(a.denominator,-1,13)%13
P=poly(Base)
assert [integra((Q(0),)*j+P) for j in range(3)]==[Q(132,10264320),Q(133,10264320),Q(134,10264320)]
@cache
def smooth(B):
    S=[1]
    for p in (2,3,5,7,11):
        V=[]
        for a in S:
            while a<=B:
                V.append(a)
                a*=p
        S=V
    return sorted(S)
def scalar(H):
    X=(*Base,*H)
    return dict(zip(X,map(integra,card(X)),strict=True))
def pairbuf(A,B):
    (n,d),(u,v)=A,B
    return strip(n*v-u*d),strip(134*d*v-133*(n*v+u*d)+132*n*u)

def run(h,span):
    J=tuple(int(x*36) for x in Base)
    B=532*h*h # proved bound for the entire unpaid numerator of E
    pool={r:[] for r in T}
    for d in smooth(h):
        M=min(h,span*d)
        for r in T:
            k=r*d%13
            for n in range(k-13*((M+k)//13),M+1,13):
                if gcd(n,d)!=1:continue
                u=1
                for j in J:
                    z=strip(36*n-j*d)
                    if not z:break
                    u*=z
                    if u>B:break
                else:pool[r].append(((n,d),u))
    r0,r1,r2=sorted(T,key=lambda a:len(pool[a]),reverse=True)
    A,B,Cs=pool[r0],pool[r1],pool[r2]
    bucket=defaultdict(list)
    for a,en in A:bucket[en].append(a)
    budgets=tuple(sorted(bucket))
    hist=Counter();found=[];controls=[]
    print("local prime-budget pool sizes at height",h,{i:len(p) for i,p in pool.items()},flush=True)
    for b,db in B:
        for c,dc in Cs:
            g,Ea=pairbuf(b,c)
            if not Ea or gcd(db,dc)>1 or gcd(g,db*dc)>1:continue
            for da in budgets:
                if da>Ea:break
                if Ea%da or gcd(da,db*dc*g)>1:continue
                for a in bucket[da]:
                    gab,Ec=pairbuf(a,b)
                    gac,Eb=pairbuf(a,c)
                    if not Eb or not Ec:continue
                    if gcd(gab,da*db*dc*g*gac)>1 or gcd(gac,da*db*dc*g)>1:continue
                    if Ea%(da*gab*gac) or Eb%(db*gab*g) or Ec%(dc*gac*g):continue
                    hist['exact coupled head divisibilities']+=1
                    H=tuple(sorted((Q(*a),Q(*b),Q(*c))))
                    W=scalar(H)
                    if not all(map(paid,W.values())):
                        hist['unpaid fixed score']+=1;continue
                    th=W[1]
                    assert th and md(th)==6
                    assert all(sum(w*x**k for x,w in W.items())==Q(1,k+1) for k in range(12))
                    taps=[W[x]*(1-x)/(2*th) for x in H]
                    record=dict(head=list(map(str,H)),theta=str(th),taps=list(map(str,taps)),
                                weights=[(str(x),str(w)) for x,w in sorted(W.items())])
                    print("literal scalar",H,"theta",th,"first paid?",[paid(t) for t in taps],flush=True)
                    controls.append(record)
                    if any(map(paid,taps)):
                        assert all(taps)
                        print("PAID FIRST",record,flush=True)
                        hist['paid first']+=1;found.append(record)
    print('root result',h,hist,flush=True)
    if h==173028 and span>=h:
        assert not found
        assert sorted(tuple(map(Q,p["head"])) for p in controls)==[
          (Q(-1,2),Q(-1,3),Q(1,3)),(Q(-1,2),Q(1,3),Q(7,18)),(Q(-1,2),Q(1,3),Q(3,4))]
        assert all(all(not paid(Q(u)) for u in p["taps"]) for p in controls)
        print("exact complete height-173028 classification with no interval cutoff")
if __name__=='__main__':
    # Fast exact independent reconstruction on the integer sieve's output.
    if len(sys.argv)==2 and not sys.argv[1].isdigit():
        fi=Path(sys.argv[1])
        H=[tuple(sorted(map(Q,z.split()))) for z in fi.read_text().splitlines() if '/' in z]
        X=[(Q(-1,2),Q(-1,3),Q(1,3)),(Q(-1,2),Q(1,3),Q(7,18)),(Q(-1,2),Q(1,3),Q(3,4))]
        assert sorted(H)==X
        for h in sorted(H):
            W=scalar(h)
            assert all(map(paid,W.values()))
            assert all(sum(w*t**j for t,w in W.items())==Q(1,j+1) for j in range(12))
            th=W[1]
            assert md(th)==6
            f=[W[t]*(1-t)/(2*th) for t in h]
            assert all(x and not paid(x) for x in f)
            print('exact scalar',h,'terminal',th,'three unpayable taps',f)
    else:
        run(173028,173028)
