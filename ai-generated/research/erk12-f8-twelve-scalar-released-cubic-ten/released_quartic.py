"""Exact real release of a second genuine cubic cofactor, standalone local frames."""
from flint import fmpq as Q,fmpq_poly as P
from sympy import Matrix, Rational as S
from itertools import combinations
from math import prod

Z,O=Q(0),Q(1)

def gauss(A,B):
 n=len(A);A=[list(r)+[b]for r,b in zip(A,B)]
 for i in range(n):
  k=next(j for j in range(i,n)if A[j][i]); A[i],A[k]=A[k],A[i]
  p=A[i][i];A[i]=[z/p for z in A[i]]
  for j in range(n):
   if j==i:continue
   r=A[j][i]
   if r:A[j]=[x-r*y for x,y in zip(A[j],A[i])]
 return [r[-1]for r in A]

def dot(a,b):return sum((v*w for v,w in zip(a,b)),Z)

def nodal(a):return prod((P([-v,O])for v in a),start=P([O]))

def interp(x,y):
 Q0=P()
 for i,(u,v) in enumerate(zip(x,y)):
  f=nodal(x[:i]+x[i+1:]);Q0+=(v/f(u))*f
 return Q0

def sdata(y,R):return [[x**j for x in y]for j in range(1,4)]+[[z*x**j for x,z in zip(y,R)]for j in range(3)]

def choose(A):
 n=len(A[0]); k=len(A)
 for idx in combinations(range(k),n):
  try:
   gauss([A[i]for i in idx],[Z]*n)
   return list(idx)
  except StopIteration:pass
 raise ValueError("incomplete donor rank")

def aliases(y,gamma):
 R=[1/x for x in gamma];A=sdata(y,R); ix=choose(A); nn=[]
 first=[a for a in range(len(A)) if a not in ix]
 for j in first:
  C=gauss(list(map(list,zip(*(A[i]for i in ix)))),A[j])
  v=[Z]*6;v[j]=O
  for i,c in zip(ix,C):v[i]=-c
  assert all(not dot(v,row)for row in zip(*A))
  I=P([Z,Z,v[0]/2,v[1]/3,v[2]/4])
  L=interp(y[:4],[g*I(x)for x,g in zip(y[:4],gamma[:4])])
  nn.append((I,L))
 return A,ix,nn

def early(data,w):
 s,u,t,hs,hu,ht,k=map(Q,data)
 z=O-1/k
 D=P([(k-1)/2,-k/2])
 y=[O,s,u,t]; h=[-O/2,hs,hu,ht]
 if len(set([Z,*y]))!=5 or any(not v for v in h)or any(not D(v)for v in y):raise ValueError('live')
 R=[j/D(j0)for j0,j in zip(y,h)]
 co=[1/x for x in R]
 G=[[],[s*s/2+hs]]
 F=P([-1,1])*(-G[1][0]/(2*hs*(s-1)))
 V=sdata(y,R)
 G.append(gauss([y[:2],h[:2]],[u*u/2+hu,hu*F(u)]))
 Ex=interp(y[:3],[(dot(r,V[1])-x**3/3)/q for r,x,q in zip(G,y[:3],R[:3])])
 if not Ex(z):raise ValueError("no independent cubic")
 G.append(gauss([y[:3],V[1][:3],h[:3]],[t*t/2+ht,t**3/3+R[3]*Ex(t),ht*F(t)]))
 Q3=interp(y,[(dot(r,V[2])-x**4/4)/rr for r,x,rr in zip(G,y,R)])
 qs=[interp(y,[dot(r,V[j])/rr for r,rr in zip(G,R)])for j in (3,4,5)]
 assert D[0]*qs[0]+D[1]*qs[1]==D*F
 BB=[D,Ex,Q3,*qs]
 def target(x,rr):
    return [x**(j+1)/(j+1)+rr*BB[j-1](x)for j in (1,2,3)]+[rr*g(x)for g in qs]
 for i,g in enumerate(G):
    assert [dot(g,v)for v in V]==target(y[i],R[i])
 A,ix,al=aliases(y,co);(I,J),(L,M)=al
 f=(I*M-J*L)
 mod=P([0,0,1])*nodal(y)
 q,r=divmod(f,mod)
 if r or q.degree()!=1:raise ValueError("nonregular fourth actual receiver")
 v=-q[0]/q[1]
 if v in [Z,*y]or not D(v):raise ValueError('v distinct')
 def ratio(x,al):
    gg=None
    for I,J in al:
      a,b=I(x),J(x)
      if a:gg=b/a;break
    if gg is None or not gg:raise ValueError('dark c')
    assert all(gg*A(x)==B(x)for A,B in al)
    return gg
 vv=ratio(v,al)
 sz=target(v,1/vv)
 gv=gauss([A[i]for i in ix],[sz[i]for i in ix])
 assert [dot(gv,r)for r in A]==sz
 G.append(gv);y.append(v);co.append(vv)
 A,ix,al=aliases(y,co)
 if w in [Z,*y]or not D(w):raise ValueError('w distinct')
 ww=ratio(w,al);rt=target(w,1/ww)
 gw=gauss([A[i]for i in ix],[rt[i]for i in ix])
 assert [dot(gw,r)for r in A]==rt
 G.append(gw);y.append(w);co.append(ww)
 A,ix,al=aliases(y,co);assert len(ix)==6 and not al
 return dict(y=y,gamma=co,G=G,D=D,E=Ex,F=F,BB=BB,targets=target,
             high=Q3, alias_projection=q)
