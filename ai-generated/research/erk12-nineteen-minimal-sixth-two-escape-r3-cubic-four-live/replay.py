"""Exact Jacobi projection, signed quiet gate, and all finite field residues."""
import sympy as s
import flint as F
from itertools import combinations
from math import prod
X,y,S,P=s.symbols("X y S P")
J5=s.expand(s.jacobi(5,0,1,2*X-1)); J6=s.expand(s.jacobi(6,0,1,2*X-1))
T,r=s.div(J5.subs(X,y)*J6-J6.subs(X,y)*J5,X-y,X);assert r==0
T0=s.Poly(T,X).LC()
assert s.expand(T0-1716*J5.subs(X,y))==0 and s.gcd(J5,J6)==1
(_,t4,t3,t2,t1,t0)=[s.cancel(c/T0) for c in s.Poly(T,X).all_coeffs()]
f2=t4+S
f1=t3+S*f2-P
f0=t2+S*f1-P*f2
U=s.expand((1+y+y*y+y**3)/4+(1+y+y*y)*f2/3+(1+y)*f1/2+f0)
alpha=t4+2*S+(1+y)/2
U0=U.subs(P,0); assert s.cancel(U-(U0-alpha*P))==0
E1=t1+S*f0-P*f1
E0=t0-P*f0
def primitive(q,*vs):
 return s.Poly(s.fraction(s.cancel(q))[0],*vs).primitive()[1]
A=primitive(E1.subs(P,U0/alpha),S,y)
B=primitive(E0.subs(P,U0/alpha),S,y)
Sing=primitive(U0.subs(S,s.solve(alpha,S)[0]),y)
assert (A.degree(S),A.degree(y),B.degree(S),B.degree(y),Sing.degree())==(6,21,6,21,18)
C=F.fmpz_mpoly_ctx.get(['S','y']); sv,yv=C.gens()
def toF(p):return C.from_dict({m:int(z) for m,z in p.terms()})
g=toF(A).resultant(toF(B),0)
assert g.degrees()==(0,222)
poly=F.fmpz_poly([int(g[(0,i)]) for i in range(int(g.degrees()[1])+1)])
assert sorted((z.degree(),e) for z,e in poly.factor()[1])==[(5,18),(18,4),(60,1)]
ps=F.fmpz_poly([int(Sing.nth(i)) for i in range(Sing.degree()+1)])
assert ps.degree()==18


fac=poly.factor()[1]
F60=[z for z,e in fac if z.degree()==60][0]
j5=F.fmpz_poly([int(c) for c in reversed(s.Poly(J5,X).all_coeffs())])
resdiv,rem=divmod(poly,j5**18*ps**4*F60)
assert rem==0 and resdiv.degree()==0 and resdiv[0]!=0
assert (F60*ps).degree()==78
print("exact upper projection: degree222 = J5^18 * S18^4 * R60 up to nonzero scale")
coeffs=[int(i) for i in (F60*ps).coeffs()]
# Build coefficient evaluation in arbitrary degree extensions of GF(p).
def uni(q,ni,sy,K):
   h=s.Poly(q,sy)
   z=K.zero()
   for t in h.all_coeffs():
    a=s.Rational(t); z=z*ni+K(int(a.p))/K(int(a.q))
   return z
def evr(q,yi,K):
   m,d=s.fraction(s.cancel(q))
   return uni(m,yi,y,K)/uni(d,yi,y,K)
def extpoly(q,u,yi,K,PP):
   return PP([evr(c,yi,K) for c in reversed(s.Poly(q,u).all_coeffs())])
def evs(q,vi,si,yi,K,PP):
   return extpoly(q,vi,yi,K,PP)(si)
def qev(q,si,v,K,PP):
   return PP([evr(t,si,K) for t in reversed(s.Poly(q,v).all_coeffs())])
def check_gate(K,PP,yi,ss,pp,tt):
   x=PP.gen(); zz=PP([ss,-1])
   Q=x*x-ss*x+pp
   G,r=divmod(tt,Q)
   if r!=0: return True,'division'
   if G.degree()!=3: raise AssertionError()
   co_pol=tt*(x-yi)
   def mu(z):
    return sum(co_pol[k]*sum(z**(k-1-j)*(K.one()/K(j+2)) for j in range(k)) for k in range(1,7))
   def up(z):
    val=K.zero() if isinstance(z,type(K.zero())) else PP.zero()
    for j in range(4):
     val+=G[j]*((1-z**(j+2))*(K.one()/K(j+2))-yi*(1-z**(j+1))*(K.one()/K(j+1)))
    return val
   l1=sum(G[j]*x**(j+2)*(K.one()/K(j+2)) for j in range(4))
   l2=sum(G[j]*x**(j+3)*(K.one()/K(j+3)) for j in range(4))
   bz=mu(zz)*up(zz)
   by=mu(yi)*up(yi)
   q=l1*(zz*bz-yi*by)-l2*(bz-by)
   q=q%Q
   gg=q.gcd(Q)
   return gg.degree()==0,gg.degree()


p=17
cp=F.fmpz_mod_poly_ctx(p)
Fp=cp(coeffs)
assert Fp.degree()==78 and Fp.gcd(cp([int(v) for v in j5.coeffs()])).degree()==0
assert cp([int(k) for k in F60.coeffs()]).gcd(cp([int(k) for k in ps.coeffs()])).degree()==0
unit,fac0=Fp.factor()
fac=sorted(fac0,key=lambda z:(z[0].degree(),[int(c) for c in z[0].coeffs()]))
assert [(f.degree(),e) for f,e in fac]==[(j,1) for j in [1,3,3,5,6,7,8,8,9,28]]
check=cp([int(unit)])
for f,e in fac:
 assert f.is_irreducible()
 check*=f**e
assert check==Fp
table=[]
for ff,e in fac:
 K=F.fq_default_ctx(modulus=ff.monic()); PP=F.fq_default_poly_ctx(K)
 yi=K.gen()
 tt=PP([evr(t,yi,K) for t in [t0,t1,t2,t3,t4]]+[1])
 assert tt.degree()==5 and tt[5]==K.one()
 al=extpoly(alpha,S,yi,K,PP)
 assert al.degree()==1 and al[1]==K(2)
 d0=extpoly(A.as_expr(),S,yi,K,PP);d1=extpoly(B.as_expr(),S,yi,K,PP)
 H=d0.gcd(d1)
 assert not H.is_zero()
 while H.degree()>0 and H.gcd(al).degree()>0: H=H//H.gcd(al)
 assert H.degree() in (0,1)
 reg,sing='none','upper-singular-fails'
 if H.degree()==1:
  ss=-H[0]/H[1]
  assert al(ss)!=0
  pp=extpoly(U0,S,yi,K,PP)(ss)/al(ss)
  ok,gate=check_gate(K,PP,yi,ss,pp,tt)
  assert ok and gate==0
  reg='eta determinant coprime'
 ss=-al[0]/al[1]
 if extpoly(U0,S,yi,K,PP)(ss)==0:
  ea=PP([extpoly(c,S,yi,K,PP)(ss) for c in reversed(s.Poly(E1,P).all_coeffs())])
  eb=PP([extpoly(c,S,yi,K,PP)(ss) for c in reversed(s.Poly(E0,P).all_coeffs())])
  hh=ea.gcd(eb)
  assert not hh.is_zero() and hh.degree()==0
  sing='singular lower coprime'
 table.append((ff.degree(),reg,sing))
assert sum(q[1]=='eta determinant coprime' for q in table)==6
assert sum(q[2]=='singular lower coprime' for q in table)==4
print("mod17 all algebraic residue factors:",table)

E,r=s.div(J6-J5,X-1,X)
assert r==0 and s.degree(E,X)==5
p=113
roots=[7,21,57,93,107]
assert len(set(roots))==5 and s.Poly(E,X).LC()%p and all(z not in (0,1) and E.subs(X,z)%p==0 for z in roots)
def fixed(z,uvw):
 G=s.Poly((X-1)*s.prod(X-u for u in uvw),X)
 return sum(int(a)*(1-pow(z,k+1,p))*pow(k+1,-1,p) for (k,),a in G.terms())%p
tests=[fixed(z,uvw) for z in roots for uvw in combinations([r for r in roots if r!=z],3)]
assert len(tests)==20 and prod(tests)%p==6
print("y=1 fixed split prime113: 20 penultimate oriented tests, product6")
