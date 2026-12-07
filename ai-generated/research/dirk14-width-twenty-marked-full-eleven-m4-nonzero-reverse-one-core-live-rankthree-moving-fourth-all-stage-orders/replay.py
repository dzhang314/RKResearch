#!/usr/bin/env python3
import sympy as s
from functools import reduce
x,a,y,q,r=s.symbols('x a y q r')
L=lambda n:s.legendre(n,2*x-1)
K6=s.cancel((L(6)-L(7))/(1-x));K7=s.cancel((L(7)-L(8))/(1-x))
R0, rem0=s.div(K6.subs(x,a)*K7-K7.subs(x,a)*K6,x-a,x)
assert s.expand(rem0)==0
R=s.Poly(R0.subs(x,a*y),y,a,domain=s.QQ).primitive()[1].as_expr()
assert s.degree(R,y)==6
c=list(reversed(s.Poly(R,y).all_coeffs()))
d=c[6]
assert s.cancel(d/(a**6*K6.subs(x,a))).is_Rational
tn=c[5]-d*q
un=c[4]-d*r-q*tn
vn=-9*tn-10*un-8*d
wn=6*tn+5*un+6*d
E=[3*vn+30*q*un+30*r*tn-30*c[3],wn+3*q*vn+30*r*un-30*c[2],q*wn+3*r*vn-30*c[1],r*wn-30*c[0]]
pn=s.Poly(E[0],r)
assert pn.degree()==1
D,N=pn.nth(1),-pn.nth(0)
D=s.Poly(D,a,q);N=s.Poly(N,a,q)
guard=s.Poly(a*K6.subs(x,a),a,q)
def strip(v,guard):
 while True:
  g=v.gcd(guard)
  if g.total_degree()==0:return v.primitive()[1]
  v=v.exquo(g)
g=D.gcd(N)
assert strip(g,guard).total_degree()==0
D=D.exquo(g);N=N.exquo(g)
out=[]
for e in E[1:]:
 pr=s.Poly(e,r);v=s.Poly(0,a,q)
 assert pr.degree()<=2
 for j in range(3):v+=s.Poly(pr.nth(j),a,q)*N**j*D**(2-j)
 v=strip(v,guard*D)
 out.append(v)
print('cleared regular degrees',[(v.degree(a),v.degree(q)) for v in out],flush=True)
res=[]
for j in (1,2):
 v=s.Poly(s.resultant(out[0].as_expr(),out[j].as_expr(),q),a)
 assert not v.is_zero
 res.append(v)
print('regular resultant degrees',[v.degree() for v in res],flush=True)
R0=strip(res[0].gcd(res[1]),s.Poly(a*K6.subs(x,a),a)).monic()
factors=s.factor_list(R0)[1]
print('unguarded common factors',[(v.degree(),m) for v,m in factors],flush=True)
# Quotient field of the exact irreducible a-factor, and Euclidean gcd in q.
for mp,multiplicity in factors:
 assert mp.is_irreducible
 m=mp.monic()
 zero=s.Poly(0,a,domain=s.QQ);one=s.Poly(1,a,domain=s.QQ)
 def red(v):return s.Poly(v,a,domain=s.QQ).rem(m)
 def trim(w):
  w=list(w)
  while w and w[-1].is_zero:w.pop()
  return w
 def convert(v):
  p=s.Poly(v.as_expr(),q)
  return trim([red(p.nth(j)) for j in range(p.degree()+1)])
 def rem(u,v):
  u=trim(u)
  assert v
  inv=v[-1].invert(m)
  while len(u)>=len(v):
   j=len(u)-len(v);coef=(u[-1]*inv).rem(m)
   for i,w in enumerate(v):u[j+i]=(u[j+i]-coef*w).rem(m)
   u=trim(u)
  return u
 def gcd(u,v):
  while v:u,v=v,rem(u,v)
  if not u:return []
  inv=u[-1].invert(m)
  return [(w*inv).rem(m) for w in u]
 gg=reduce(gcd,map(convert,out))
 dd=convert(D)
 assert len(dd)==2
 print('factor degree',m.degree(),'common q gcd degree',len(gg)-1,flush=True)
 while len(gg)>1:
  h=gcd(gg,dd)
  if len(h)==1:break
  # divide gcd polynomial by its monic linear common factor exactly.
  assert len(h)==2 and h[-1]==one
  v=gg[:];quot=[zero]*(len(v)-1)
  for j in range(len(quot)-1,-1,-1):
   quot[j]=v[j+1]
   v[j]=(v[j]-quot[j]*h[0]).rem(m)
  assert v[0].is_zero
  gg=trim(quot)
 assert len(gg)==1

# Singular D0: q=(d+c5)/(2d), test original four coefficient equations.
q0n=d+c[5];q0d=2*d
def subclear(e):
 pr=s.Poly(e,q);v=s.Poly(0,a,r)
 for j in range(pr.degree()+1):
  v+=s.Poly(pr.nth(j),a,r)*s.Poly(q0n,a,r)**j*s.Poly(q0d,a,r)**(pr.degree()-j)
 return strip(v,s.Poly(a*K6.subs(x,a),a,r))
ex=[subclear(e) for e in E]
assert ex[0].degree(r)==0
gg=s.Poly(ex[0].as_expr(),a,domain=s.QQ)
degrees=[]
for j in (2,3):
 v=s.Poly(s.resultant(ex[1].as_expr(),ex[j].as_expr(),r),a,domain=s.QQ)
 degrees.append(v.degree())
 gg=gg.gcd(v)
assert gg.degree()==0
print('singular compatibility degree',ex[0].degree(a),'resultant degrees',degrees,'gcd one',flush=True)
