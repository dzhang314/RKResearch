#!/usr/bin/env python3
"""Exact grade-six physical port and low-band replay for rational DIRK."""
from fractions import Fraction as Q
from functools import cache
from math import lcm,prod
from itertools import combinations
from pathlib import Path
import argparse,json

def strip(d):
    for p in (2,3,5,7,11):
        while d%p==0:d//=p
    return d

def paid(d):return strip(d.denominator)==1

def dot(a,b):return sum(x*y for x,y in zip(a,b,strict=True))
def poly(nodes):
    f=[Q(1)]
    for a in nodes:f=[x-a*y for x,y in zip([Q(0)]+f,f+[Q(0)],strict=True)]
    return f

def prim(f,c):return sum(x*c**(j+1)/(j+1) for j,x in enumerate(f))
def cards(nodes):
    return [[x/prod(c-y for y in nodes if c!=y) for x in poly(y for y in nodes if c!=y)] for c in nodes]

def matrix(c):
    o,u,v,w,z=c
    A=[[Q(0)]*5 for _ in c]
    A[1][:2]=[u/2,u/2]
    b=A[4]=[prim(f,z) for f in cards(c)]
    if not b[2] or not b[3]:return None
    g1=u**3/6
    g2=b[1]*(w-u)*g1/(b[2]*(v-w))
    g3=b[1]*(u-v)*g1/(b[3]*(v-w))
    A[2][:3]=[prim(f,v)+f[2]*g2 for f in cards(c[:3])]
    h2=dot(A[2],[x**3 for x in c])-v**4/4
    h3=-(b[1]*u**4/4+b[2]*h2)/b[3]
    A[3][:4]=[prim(f,w)+f[2]*g3+f[3]*h3 for f in cards(c[:4])]
    return A

COUNTS=(1,1,2,4,9,20,48,115,286,719,1842,4766)
@cache
def size(t):return 1+sum(map(size,t))
@cache
def fact(t):return size(t)*prod(map(fact,t))
@cache
def all_trees(n):
    if n==1:return ((),)
    U=[t for k in range(1,n) for t in all_trees(k)]
    def multisets(k,i):
        if not k:yield ();return
        for j in range(i,len(U)):
            v=U[j];s=size(v)
            if s>k:break
            for m in multisets(k-s,j):yield (v,)+m
    T=tuple(multisets(n-1,0));assert len(T)==COUNTS[n-1];return T

def rank(rows):
    M=[list(f) for f in rows];r=0
    for j in range(len(M[0])):
        k=next((i for i in range(r,len(M)) if M[i][j]),None)
        if k is None:continue
        M[r],M[k]=M[k],M[r]
        for i in range(r+1,len(M)):
            c=M[i][j]/M[r][j]
            if c:M[i]=[x-c*y for x,y in zip(M[i],M[r],strict=True)]
        r+=1
    return r

def rooted_audit(A,c,n):
    assert all(not a for i,row in enumerate(A) for j,a in enumerate(row) if i<j)
    assert all(sum(a)==x for a,x in zip(A,c,strict=True))
    @cache
    def phi(t):return [prod(P[i] for P in map(primitive,t)) for i in range(len(c))]
    @cache
    def primitive(t):return [dot(row,phi(t)) for row in A]
    E=[];R=[]
    for k in range(1,n+1):
        T=all_trees(k)
        for t in T:E.append([a-Q(k,fact(t))*x**(k-1) for a,x in zip(phi(t),c,strict=True)])
        R.append(rank(E))
    return E,R

def run(H):
    K=sorted({Q(i,j) for j in range(1,H+1) for i in range(-H,H+1) if i and i!=j and paid(Q(i,j))},key=lambda a:(max(abs(a.numerator),a.denominator),a))
    G=[]
    for u in K:
        for v in K:
            if u==v or not (divisor:=30*u*v-20*u-20*v+15):continue
            w=(20*u*v-15*u-15*v+12)/divisor
            c=(Q(0),u,v,w,Q(1))
            if not paid(w) or len(set(c))!=5:continue
            A=matrix(c)
            if A is None or not all(paid(a) for r in A for a in r):continue
            D=lcm(*(a.denominator for r in A for a in r))
            G.append((D,c,A))
    G.sort();print('fully paid samples',len(G),'of clock height',H)
    for D,c,A in G[:8]:
        E,R=rooted_audit(A,c,7)
        assert all(not e[0] and not e[4] for e in E[:sum(COUNTS[:6])])
        assert R[4]==2 and R[5]==3
        print('D',D,'clocks',','.join(map(str,c)),'residual rank by grade',R)
    if G:
        D,c,A=G[0]
        Path('early5.json').write_text(json.dumps(dict(c=list(map(str,c)),A=[list(map(str,r)) for r in A]),separators=(',',':'))+'\n')

def verify(path):
    F=json.loads(Path(path).read_text());A=[list(map(Q,r)) for r in F['A']];c=list(map(Q,F['c']))
    E,R=rooted_audit(A,c,7)
    assert all(not e[0] and not e[4] for e in E[:sum(COUNTS[:6])])
    assert any(e[4] for e in E[sum(COUNTS[:6]):])
    assert R[4]==2 and R[5]==3
    D=lcm(*(a.denominator for r in A for a in r));assert paid(Q(1,D))
    print('85 actual rooted vectors; 37 grade-six-pure identities each at 0 and last; exact full ranks',R)
    print('literal clocks',','.join(map(str,c))); print('common denominator',D)
if __name__=='__main__':
    cli=argparse.ArgumentParser(); cli.add_argument('--search',type=int);cli.add_argument('path',nargs='?',default='early5.json');ns=cli.parse_args()
    if ns.search:run(ns.search)
    else:verify(ns.path)
