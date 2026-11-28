#!/usr/bin/env python3
"""A different old chart: allow an actual row-7 tap to preceding pure row 6."""
from fractions import Fraction as Q
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'dirk12-two-copy-old-prefix-classification'))
from tangent import prefix_general,paid,card,val,prim
from itertools import product
from math import lcm
import json
def det(R):
 a,b,c=R
 return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
def solve(a,t,s,Z):
 O=prefix_general(a,Z,t,s)
 if O is None:return None
 C,A=O
 C=tuple(x*Z for x in C);A=[[x*Z for x in row] for row in A]
 if not all(paid(x) for o in A[:7]+[A[8]] for x in o):return None
 R=lambda r,i:[sum(c**5*x for c,x in zip(C,r))-(C[i]**6/6 if i else 0),r[3],r[4]]
 r=[R(A[i],i) for i in (5,6,7)]
 D=(0,3,4,5,7); L=card(tuple(C[j] for j in D))
 w=[Q(0)]*9;w[6]=1
 for j,F in zip(D,L,strict=True):w[j]=-val(F,t)
 v=R(w,0)
 J=det([*r[:2],v])
 if not J:return None
 x=-det(r)/J
 if not x:return None
 A[7]=[o+x*q for o,q in zip(A[7],w,strict=True)]
 assert not det([*r[:2],R(A[7],7)])
 if not all(paid(x) for x in A[7]):return None
 return C,A,x
def verify(c,A,G):
    V=[]
    for n in range(1,8):
      W=[]
      def trees(k,I,num,v):
        if not k:
            W.append((n,n*num,v,[sum(x*y for x,y in zip(a,v,strict=True)) for a in A]));return
        for j in range(I,len(V)):
          i,m,f,q=V[j]
          if i>k:break
          trees(k-i,j,num*m,[x*y for x,y in zip(v,q,strict=True)])
      trees(n-1,0,1,[Q(1)]*10)
      V.extend(W)
    assert len(V)==85
    L=card(tuple(c[i] for i in G)); F=[]
    for n,num,v,_ in V:
      if n<7:
        assert all(v[i]==Q(n,num)*c[i]**(n-1) for i in G)
      else:
        assert all(v[i]==Q(n,num)*c[i]**(n-1) for i in (8,9))
        F.append([Q(n,num)]+[sum(-v[i]*l[j] for i,l in zip(G,L,strict=True)) for j in range(6)])
    r=0
    for j in range(7):
      k=next((k for k in range(r,len(F)) if F[k][j]),None)
      if k is None:continue
      F[k],F[r]=F[r],F[k]
      q=F[r][j];F[r]=[x/q for x in F[r]]
      for k in range(r+1,len(F)):
        q=F[k][j]
        if q:F[k]=[x-q*y for x,y in zip(F[k],F[r],strict=True)]
      r+=1
    assert r==3
    assert all(A[8][i]==val(prim(l),c[8]) for i,l in zip(G,L,strict=True))
    print('85 old rooted vectors, both true size-seven copies, exact residual rank',r,flush=True)

if __name__=='__main__':
    a,t,s,Z,U=map(Q,('4/5','-3/5','1/5','-1','-2'))
    X=solve(a,t,s,Z)
    assert X
    c,A,eta=X
    assert eta==Q(-13,14700) and Z not in (2,2*t,2*s)
    print('a,t,s,Z,added row7 tap:',a,t,s,Z,eta)
    c=(*c,U)
    A=[r+[Q(0)] for r in A]
    J=(0,5,6,7,8,9)
    A.append([Q(0)]*10)
    for i,F in zip(J,card(tuple(c[k] for k in J)),strict=True):A[9][i]=val(prim(F),U)
    assert all(paid(v) for r0 in A for v in r0)
    assert tuple(sum(r) for r in A)==c
    verify(c,A,J)
    D=lcm(*(v.denominator for row in A for v in row))
    assert D==6985440000
    print('raw factorial-paid nonreflected all 10 old rows, with U=',U,'common denominator',D)
    Path('changed-stencil-new-old.json').write_text(json.dumps(dict(a=str(a),t=str(t),s=str(s),Z=str(Z),U=str(U),c=list(map(str,c)),A=[list(map(str,row)) for row in A]),separators=(',',':'))+'\n')
