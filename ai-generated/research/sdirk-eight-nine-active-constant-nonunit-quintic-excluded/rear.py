"""Original rational eliminant and common rear-gap polynomials, before any proof-place reduction."""
import sympy as sy
from flint import fmpq_poly as Z,fmpq
from functools import lru_cache
from math import prod
u,g=sy.symbols('u g')
def zpoly(P):
 q=sy.Poly(P,g,domain=sy.QQ);return Z([fmpq(int(w.p),int(w.q)) for w in q.all_coeffs()[::-1]])
def V(P):return [zpoly(c) for c in sy.Poly(P,u).all_coeffs()[::-1]]
def trim(a):
 while a and not a[-1]:a.pop()
 return a
def ugcd(a,b,M):
 def inv(z):
  d,r,_=z.xgcd(M);assert d.degree()==0;return r/d[0]
 def rem(a,b):
  v=inv(b[-1]);a=a.copy()
  while len(a)>=len(b):
   i=len(a)-len(b);t=(v*a[-1])%M
   for j in range(len(b)):a[i+j]=(a[i+j]-b[j]*t)%M
   trim(a)
  return a
 a=trim([z%M for z in a]);b=trim([z%M for z in b])
 while b:a,b=b,rem(a,b)
 q=inv(a[-1]);return [(v*q)%M for v in a]
def wronskian():
 L3=Z([-1,12,-30,20])/20;L4=Z([1,-20,90,-140,70])/70;L5=Z([-1,30,-210,560,-630,252])/252;t=Z([0,1])
 def W(f):return Z([sum(f[j]/(j-i) for j in range(i+1,f.degree()+1)) for i in range(f.degree())])
 c=L3*W(L4)-L4*W(L3);ratio=(t-fmpq(1,2))*L4-L5;q,r=divmod(ratio,L3);assert not r and q.degree()==0 and c.degree()==0 and c[0]!=0;assert W(t*L4)==t*W(L4);print('exact adjacent monic Wronskian and beta4',c[0],q[0],flush=True);return c[0],q[0]
def L(y):return 1-20*y+90*y**2-140*y**3+70*y**4
@lru_cache(None)
def sections(st):
 k=1+2*u-u*u;H=-2+u+4*u**2-u**3;J=2+3*u-12*u**2+4*u**3;A=sy.cancel((L(g*(1+u))-k*L(g))/u);B=sy.cancel((L(g*(3-u))-k*L(g))/(2-u)) if st else sy.cancel((H*L(g*(1+2*u))+k*J*L(g))/u);assert sy.denom(A)==sy.denom(B)==1
 P=sy.Poly(sy.resultant(A,B,u),g,domain=sy.QQ);co,fac=P.factor_list();assert co*prod(f**m for f,m in fac)==P;out=[]
 for f,m in fac:
  M=zpoly(f.as_expr());M=M/M.leading_coefficient()
  if M==Z([0,1]):continue
  U=ugcd(V(A),V(B),M);guard=Z([-1 if st else 0,1]);h=ugcd(U,[Z([c]) for c in guard.coeffs()],M)
  if len(h)>1:assert U==h and len(h)==2;continue
  out.append((M,U));print('original rear diagonal/gap/multiplicity',st,M.degree(),len(U)-1,m,flush=True)
 assert sorted((M.degree(),len(U)-1) for M,U in out)==([(1,2),(4,2)] if st else [(23,1)]);return out
