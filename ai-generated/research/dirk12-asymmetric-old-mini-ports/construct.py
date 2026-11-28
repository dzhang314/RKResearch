#!/usr/bin/env python3
from fractions import Fraction as Q
from functools import lru_cache
from pathlib import Path
from math import lcm,prod
import json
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
def row(c,i,J):
    v=[Q(0)]*len(c)
    b=tuple(c[j] for j in J)
    if len(set(b))!=len(J):return None
    for j,L in zip(J,card(b),strict=True):
        v[j]=val(prim(L),c[i])
    return v
def make_field(a,v,t,s,z,u):
    if a==Q(1,2):return None
    d=(3-5*a)/(5-10*a)
    g=z/v
    c=tuple(g*r for r in (0,a/4,a/2,a,d,1,t,s,v))+(u,)
    if not all(map(paid,c)):return None
    G=(0,5,6,7,8,9)
    D=((),(0,1),(0,1,2),(0,2,3),(0,2,3,4),(0,3,4,5),
       (0,3,4,5,6),(0,3,4,5,7),(0,5,6,7,8),G)
    A=[row(c,i,J) for i,J in enumerate(D)]
    if any(not a for a in A) or not all(paid(a) for r in A for a in r):return None
    return c,A,G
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
a,d,v,t,s=map(Q,('4/5','1/3','-1/2','-4/15','8/5'))
assert a and d==(3-5*a)/(5-10*a)
assert s+t==(5*a*a-3*a)/(2*a-1)
assert s*t==v*(-2*v*v+3*(s+t+1)*v-5*(s+t))/(5*(v-2))
assert (2-v)*v and v not in (2*t,2*s)
P=poly((0,1,t,s,v))
assert val(prim(P),v)==0
GI=(0,5,6,7,8,9)
D=((),(0,1),(0,1,2),(0,2,3),(0,2,3,4),(0,3,4,5),
    (0,3,4,5,6),(0,3,4,5,7),(0,5,6,7,8),GI)
def make_normal(u):
    c=(Q(0),a/4,a/2,a,d,Q(1),t,s,v,u)
    A=[row(c,i,K) for i,K in enumerate(D)]
    if any(r is None for r in A):return None
    dd=strip(lcm(*(q.denominator for r in A for q in r),*(q.denominator for q in c)))
    return dd,c,A
dd,c,A=make_normal(Q(-25,3))
assert dd
# Uniform resizing keeps literal Lagrange integration scaled accordingly.
scale=-Q(dd,2**dd.bit_length())
co=tuple(scale*q for q in c);AO=[list(scale*q for q in row) for row in A]
assert all(paid(q) for r in AO for q in r)
assert co[8]>0 and co[8] not in (1,co[9])
assert make_field(a,v,t,s,co[8],co[9])==(co,AO,GI)
print('normalized a,t,s,penultimate,ultimate:',a,t,s,v,c[9])
print('common outside-prime sizing factor:',dd,'literal scale',scale,'literal copies',co[8:])
print('maximum literal integer denominator',max(q.denominator for r in AO for q in r))
assert all(sum(r)==q for r,q in zip(AO,co,strict=True))
verify(co,AO,GI)
D=lcm(*(q.denominator for r in AO for q in r))
print('literal common denominator:',D)
Path('old-asym-paid-example.json').write_text(json.dumps(dict(c=list(map(str,co)),A=[list(map(str,r)) for r in AO]),separators=(',',':'))+'\n')
