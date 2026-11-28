#!/usr/bin/env python3
"""Projective Q3 boxes, retaining every unstable and locally soluble case."""
from collections import Counter,deque
from functools import lru_cache
from pathlib import Path
from math import comb
import sympy as S
import sys
sys.path.insert(0,str(Path(sys.argv[1]).resolve()))
import replay as O

p=3
limit=20
mod=p**limit
vg=[p**i for i in range(limit+1)]
def vp(v):
    if not v:return limit
    n=0
    while v and v%p==0:v//=p;n+=1
    return n
def form(terms,x,y,c,d):
    return tuple((c-i if x else i,d-j if y else j,a%mod) for (i,j),a in terms)
# Every c or f pole is explicitly a reciprocal chart. The bidegrees
# of the discriminant and its squareclass representative are even.
z,u,v,w=(p.as_expr() for p in O.mn)
discriminant=S.Poly(u*u*v*v-4*z*v**3-4*w*u**3-27*w*w*z*z+18*w*v*u*z,
                    O.c,O.f,domain=S.ZZ)
assert discriminant.degree_list()==(32,8) and discriminant.content()==108
D=[(i,int(a)//36)for i,a in discriminant.terms()]
C=[[((i,j),O.coef[k][i][j]) for i in range(9) for j in range(3)
       if O.coef[k][i][j]]for k in range(4)]
P={(xy,k):form(Q,*xy,*( (32,8) if k==0 else (8,2) ))
   for xy in [(0,0),(0,1),(1,0),(1,1)] for k,Q in enumerate([D,*C])}

@lru_cache(None)
def cshift(xy,k,a,d):
    # Single second-axis monomial polynomial per translated first coefficient.
    Q=P[xy,k]
    m=max(i for i,j,u in Q)
    n=max(j for i,j,u in Q)
    R=[[0]*(n+1) for i in range(min(m+1,(limit-1)//d+1))]
    pow0=[pow(a,i,mod) for i in range(m+1)]
    for i,j,w in Q:
        for h in range(min(i+1,len(R))):
            R[h][j]=(R[h][j]+w*comb(i,h)*pow0[i-h]*vg[d*h])%mod
    return tuple(tuple(U)for U in R)

def translated(xy,k,a,b,d,e):
    Q=cshift(xy,k,a,d)
    n=len(Q[0])-1
    pb=[pow(b,i,mod)for i in range(n+1)]
    return {(i,j):sum(u*comb(h,j)*pb[h-j]for h,u in enumerate(R)if h>=j)*vg[e*j]%mod
      for i,R in enumerate(Q)
      for j in range(min(n+1,(limit-1-d*i)//e+1))}

def stable(Q):
    v=vp(Q.get((0,0),0))
    if v==limit:return
    if all(u%vg[v+1]==0 for k,u in Q.items()if k!=(0,0)):
        return v,Q[0,0]//vg[v]%3
def projective_simple(xs):
    d=max((i for i,a in enumerate(xs)if a),default=-1)
    roots=[(i,1)for i in range(3)if sum(a*pow(i,j,3)for j,a in enumerate(xs))%3==0]
    if d<3:roots.append((1,0))
    return len(roots)==3,roots

def check(box):
    xy,a,b,d,e=box
    D0=translated(xy,0,a,b,d,e)
    sa=stable(D0)
    if sa and (sa[0]%2 or sa[1]!=1):
        return 'odd' if sa[0]%2 else 'nonsquare'
    # stable reduction of the full projective cubic
    A=[translated(xy,k,a,b,d,e)for k in range(1,5)]
    u=min(vp(S.get((0,0),0))for S in A)
    if u<limit and all(val%vg[u+1]==0 for Q in A for j,val in Q.items()if j!=(0,0)):
        v=[S[0,0]//vg[u]%3 for S in A]
        if not O.split_by_division(v,3):return 'nonsplit'
        s,r=projective_simple(v)
        if s:return ('actual local split',sa,v,r)
        if sa:return ('square/repeated',sa,v,r)
    return 'unstable'

def run(maxd):
    seq=deque(((x,y),a,b,1,1) for x in (0,1)for y in (0,1)
          for a in (range(3)if not x else [0])for b in (range(3)if not y else [0]))
    closed=Counter();stop=Counter();un=[];first={}; maybe=[]
    while seq:
        q=seq.popleft()
        xy,a,b,d,e=q
        x=check(q)
        if x in ('odd','nonsquare','nonsplit'):closed[x]+=1;continue
        if isinstance(x,tuple):
            stop[x[0]]+=1;first.setdefault(x[0],(q,x));maybe.append(q)
            continue
        if d>=maxd and e>=maxd:
            un.append(q);continue
        # Balance the two resolutions; poles are normalized before enters here.
        if d<=e and d<maxd:
            seq.extend((xy,a+j*vg[d],b,d+1,e)for j in range(3))
        else:
            seq.extend((xy,a,b+j*vg[e],d,e+1)for j in range(3))
    print('depth',maxd,'closed',dict(closed),'stable surviving',dict(stop),'unstable',len(un),flush=True)
    for k,v in first.items(): print(' ',k,v,flush=True)
    print(' first unstable',un[:14],flush=True)
    for x in (0,1):
        cv=sorted({a+i*vg[d] for (xx,y),a,b,d,e in (un+maybe) if xx==x
                  for i in range(vg[maxd-d])})
        print(' c coordinate', '1/c' if x else 'c','mod',vg[maxd],'unexcluded',cv,flush=True)
        if maxd==4 and not x:
            assert cv==[0,4,7,13,25,27,31,34,40,52,54,58,61,67,70,79]
    return un,first
if __name__=='__main__':
    run(4)
