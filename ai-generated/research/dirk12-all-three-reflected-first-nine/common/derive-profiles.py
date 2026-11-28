#!/usr/bin/env python3
"""Build and independently verify the three raw reflected prefixes."""
from fractions import Fraction as Q
from pathlib import Path
from itertools import combinations
from math import gcd,lcm
from runpy import run_path
import json,sys
K=run_path(str(Path(__file__).with_name('top-fiber.py')))
poly,prim,card,val,paid=(K[n] for n in ('poly','prim','card','val','paid'))
P=[
  ('reflected a=-1/2','negative',('-1/2','-5/4','-1/8','-1/4'),42),
  ('reflected a=2/3','sixth',('2/3','1/9','5/9','10/9'),40),
  ('reflected a=4/5','fifth',('4/5','5/9','7/9','14/9'),46),
]
G=(0,5,6,7,8,9)
J=((),(0,1),(0,1,2),(0,2,3),(0,2,3,4),(0,3,4,5),
(0,3,4,5,6),(0,3,4,5,7),(0,5,6,7,8),G)
def build(a,t,s,z,u):
    d=(3-5*a)/(5-10*a)
    C=(Q(0),a/4,a/2,a,d,Q(1),t,s,z,u)
    A=[[Q(0)]*10 for _ in C]
    for i,idx in enumerate(J):
        for j,L in zip(idx,card(tuple(C[x] for x in idx)),strict=True):
            A[i][j]=val(prim(L),C[i])
    assert all(sum(w)==z for w,z in zip(A,C,strict=True))
    return C,A
def trees(A,n):
    V=[]
    nold=len(A)
    for k in range(1,n+1):
        local=[]
        def run(m,j,d,v):
            if not m:
                local.append((k,k*d,v,[sum(p*q for p,q in zip(row,v,strict=True)) for row in A]));return
            for i in range(j,len(V)):
                a,b,_,w=V[i]
                if a>m:break
                run(m-a,i,d*b,[p*q for p,q in zip(v,w,strict=True)])
        run(k-1,0,1,[Q(1)]*nold)
        V.extend(local)
    return V
def norm(V):
    q=lcm(*(v.denominator for v in V))
    y=tuple(int(q*v) for v in V);g=gcd(*y)
    assert g
    if next(v for v in y if v)<0:g=-g
    return tuple(v//g for v in y)
def normal(A):
    C=[A[i][3] for i in (5,6,7)];D=[A[i][4] for i in (5,6,7)]
    return norm(tuple(C[i-2]*D[i-1]-C[i-1]*D[i-2] for i in range(3)))
def verify(C,A):
    assert all(paid(x) for row in A for x in row)
    T=trees(A,7)
    assert len(T)==85
    R=card(tuple(C[j] for j in G))
    N=normal(A)
    F=[]
    for n,d,v,w in T:
        if n<7:assert all(v[j]==Q(n,d)*C[j]**(n-1) for j in G)
        else:
            assert all(v[j]==Q(n,d)*C[j]**(n-1) for j in (8,9))
            z=[Q(n,d)]+[-sum(t*L[k] for t,L in zip([v[j] for j in G],R,strict=True)) for k in range(6)]
            F.append(z)
            assert sum(c*(Q(n,d)*C[j]**6-v[j]) for c,j in zip(N,(5,6,7),strict=True))==0
    rank=0
    for i in range(7):
        j=next((j for j in range(rank,len(F)) if F[j][i]),None)
        if j is None:continue
        F[j],F[rank]=F[rank],F[j]
        w=F[rank][i];F[rank]=[q/w for q in F[rank]]
        for j in range(rank+1,len(F)):
            w=F[j][i]
            if w:F[j]=[v-w*q for v,q in zip(F[j],F[rank],strict=True)]
        rank+=1
    assert rank==3
    assert all(A[8][j]==val(prim(L),C[8]) for j,L in zip(G,R,strict=True))
    return N
CENSUS=json.loads(Path(__file__).with_name('last-clock-candidates.json').read_text())
DEST=Path(sys.argv[1]) if len(sys.argv)>1 else Path.cwd()
for key,short,cl,expected in P:
    a,t,s,z=map(Q,cl);u=Q(-1)
    C,A=build(a,t,s,z,u)
    a0=verify(C,A)
    assert len(CENSUS[key])==expected
    p=DEST/short;p.mkdir(exist_ok=True,parents=True)
    (p/'raw-old.json').write_text(json.dumps(dict(a=str(a),t=str(t),s=str(s),Z=str(z),U=str(u),c=list(map(str,C)),A=[list(map(str,row)) for row in A]),separators=(',',':'))+'\n')
    den=lcm(*(x.denominator for row in A for x in row))
    print(key,cl,'relative mini clocks',tuple(C[j]/z for j in (5,6,7)),
          'normal',a0,'paid raw old denominator',den,'85-tree old checked; rank three; complete U',expected)
