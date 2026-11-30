"""Exact irreducible elimination and the oriented degree-two coefficient field."""
from gate import *
import sympy as s
from sympy.polys.fields import field
from flint import fmpq_poly as FP, fmpq as FQ
from functools import cache

MOD=None
@cache
def inv(c):
 p=FP(list(c));g,x,y=p.xgcd(MOD)
 assert g==1
 return x

class F:
 __slots__=('a',)
 def __init__(self,a=0):
  if isinstance(a,F):self.a=a.a
  elif isinstance(a,FP):self.a=a%MOD if a.degree()>=MOD.degree() else a
  elif isinstance(a,list):self.a=FP([FQ(str(t))for t in a])%MOD
  else:self.a=FP([FQ(str(int(a) if isinstance(a,bool) else a))])
 def __bool__(a):return bool(a.a)
 def __eq__(a,b):return a.a==F(b).a
 def __add__(a,b):return F(a.a+F(b).a)
 __radd__=__add__
 def __neg__(a):return F(-a.a)
 def __sub__(a,b):return F(a.a-F(b).a)
 def __rsub__(a,b):return F(F(b).a-a.a)
 def __mul__(a,b):return F(a.a*F(b).a)
 __rmul__=__mul__
 def __truediv__(a,b):
  bb=F(b).a;assert bb
  if bb.degree()==0:return F(a.a/bb[0])
  return F(a.a*inv(tuple(bb.coeffs())))
 def __rtruediv__(a,b):return F(b)/a
 def __pow__(a,n):
  assert n>=0
  if not n:return F(1)
  g=a**(n//2)
  return g*g*a if n%2 else g*g
 def __str__(a):return str(a.a)

def trim(P):
 P=list(P)
 while P and not P[-1]:P.pop()
 return P
def remainder(a,b):
 a=trim(a);b=trim(b);assert b
 while len(a)>=len(b):
  u=a[-1]/b[-1];j=len(a)-len(b)
  for i,v in enumerate(b):a[i+j]-=u*v
  a=trim(a)
 return a
def pgcd(a,b):
 while b:
  a,b=b,remainder(a,b)
 return [u/a[-1]for u in a]

def symbolic():
 K,x,y=field('d,k',s.QQ); X,Y=x.as_expr(),y.as_expr()
 G=gate(x,y)
 A=[s.Poly(u.numer.as_expr(),X,Y)for u in G]
 a=[f for f,_ in A[0].factor_list()[1]if f.degree_list()==(2,3)]
 assert len(a)==1
 a=a[0];h=A[0].exquo(a)
 assert h.degree_list()==(3,0) and A[1].degree_list()==(5,4)
 result=s.Poly(s.resultant(a.as_expr(),A[1].as_expr(),Y),X)
 f=result.factor_list()[1]
 p=[g for g,_ in f if g.degree()==2]
 assert result.degree()==22 and len(p)==1 and all(g.degree()in(1,2)for g,_ in f)
 guard=lambda q:ev([Q(str(c))for c in s.Poly(q,X).all_coeffs()[::-1]],I(CENTER[0]-RADIUS,CENTER[0]+RADIUS)).sign()
 assert guard(h.as_expr()) and all(guard(g.as_expr())for g,_ in f if g.degree()==1)
 return X,Y,a,A[1],p[0].monic()

def numberfield():
 global MOD
 X,Y,a,b,P=symbolic()
 MOD=FP([FQ(str(c))for c in P.all_coeffs()[::-1]])
 d=F(FP([0,1]))
 def reduce_y(p):
  return [F([str(c)for c in s.Poly(p.as_expr().coeff(Y,i),X).all_coeffs()[::-1]])for i in range(p.degree(Y)+1)]
 G=pgcd(reduce_y(a),reduce_y(b))
 assert len(G)==2 and G[-1]==1
 k=-G[0]
 Gd=gate(d,k)
 assert all(not t for t in Gd)
 print('Exact factors: resultant degree 22, unique retained irreducible factor degree two, degree-one k gcd; both equations zero.')
 return d,k,P
if __name__=='__main__':numberfield()
