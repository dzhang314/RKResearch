#!/usr/bin/env python3
"""Standalone independent actual-tree replay of the compressed literal bank."""
from fractions import Fraction as Q
from math import lcm,prod
import json
from sys import argv
from pathlib import Path
from functools import cache
from itertools import combinations_with_replacement,product
B=Path(__file__).resolve().parent
J=json.loads(Path(argv[1] if len(argv)>1 else B/'compressed9.json').read_text())
A=[list(map(Q,v)) for v in J['A']];c=list(map(Q,J['c']));D=[list(map(Q,v)) for v in J['decoder']]

def dot(a,b):return sum(x*y for x,y in zip(a,b,strict=True))
def Aact(v):return [dot(r,v) for r in A]
def decode(v):return [dot(r,v) for r in D]
def ev(f,s):return sum(a*s**i for i,a in enumerate(f))
def rk(M):
    A=[r[:] for r in M];n=len(A[0]);k=0; chosen=[]
    ix=list(range(len(M)))
    for j in range(n):
        i=next((i for i in range(k,len(A)) if A[i][j]),None)
        if i is None:continue
        A[i],A[k]=A[k],A[i];ix[i],ix[k]=ix[k],ix[i];chosen.append(ix[k]);p=A[k][j]
        for i in range(k+1,len(A)):
            t=A[i][j]/p
            if t:A[i]=[x-t*y for x,y in zip(A[i],A[k],strict=True)]
        k+=1
    return k,chosen

# This catalogue uses integer partitions and multisets within each grade,
# independently of the forward constructor's recursive child suffix catalogue.
def partitions(n,m):
    if n==0:yield ();return
    for i in range(1,min(n,m)+1):
        for tail in partitions(n-i,i):yield (i,)+tail
S={1: [()]}
@cache
def v(t):
    F=tuple(Aact(v(u)) for u in t)
    return [prod(row[j] for row in F) for j in range(9)]
@cache
def density(t):
    n=1+sum(density(u)[0] for u in t)
    return n,n*prod(density(u)[1] for u in t)
for n in range(2,8):
    S[n]=[]
    for E in partitions(n-1,n-1):
        K=set(E)
        U=[list(combinations_with_replacement(S[k],E.count(k))) for k in sorted(K)]
        for t in product(*U):S[n].append(tuple(u for p in t for u in p))
assert [len(S[n]) for n in range(1,8)]==[1,1,2,4,9,20,48]
D0=lcm(*(z.denominator for r in A for z in r));D1=lcm(*(z.denominator for r in D for z in r))
assert (D0,D1)==(40236134400,1155) and D0==2**12*3**6*5**2*7**2*11
assert all(not a for i,r in enumerate(A) for j,a in enumerate(r) if j>i)
assert Aact([1]*9)==c and Aact(c)==[x*x/2 for x in c]
assert A[0][0]==0 and A[1][1]!=0
assert all(decode([x**i for x in c])==[int(i==j) for j in range(6)] for i in range(6))
for i in (0,4,7,8):
    assert [sum(r[j]*c[i]**l for l,r in enumerate(D)) for j in range(9)]==[int(i==j) for j in range(9)]
for i in (7,8):
    Jrow=[sum(r[j]*c[i]**(l+1)/(l+1) for l,r in enumerate(D)) for j in range(9)]
    assert Jrow==A[i]
E=[];TOP=[];R=[]
for n,ts in S.items():
    for t in ts:
        z,g=density(t);assert z==n;h=Q(n,g);w=v(t);e=[p-h*x**(n-1) for p,x in zip(w,c,strict=True)]; E.append(e)
        if n<=6:
            assert decode(w)==[h if j==n-1 else 0 for j in range(6)]
        else:
            f=decode(w)+[-h];TOP.append(f)
            assert all(not ev(f,c[i]) for i in (0,7,8))
        assert all(not e[i] for i in ((0,4,7,8) if n<=6 else (0,7,8)))
    R.append(rk(E)[0])
ktr,which=rk(TOP);assert R[:6]==[0,0,0,1,2,3] and ktr==4
s=dot(A[4],[x**5 for x in c])-Q(1,6);assert s==-Q(11,3600)
print('Actual ordinary-DIRK row sums and C(2), all 85 exact rooted vectors:',[len(S[n]) for n in range(1,8)])
print('Common denominators matrix/decoder:',D0,D1)
print('Ranks E through grade 7:',R)
print('All 37 dense reads, both literal degree-five integrated copies, and actual grade-seven purity verified')
print('Full top band dim 4; independent rooted shapes:',[S[7][i] for i in which])
print('Actual live size-seven residual on early nonzero port:',s)
