"""Exact degree-75 raw-origin projection and all algebraic p=17 fibres."""
import sympy as s
from itertools import combinations
from sympy.polys.agca.extensions import MonogenicFiniteExtension as Ext
X,x,a,Y=s.symbols('X x a Y')
G=X**3+a*x*X**2-(6*a+6)/5*x*x*X+(3*a+4)/10*x**3
Js=[s.Poly(s.legendre(j,2*X-1),X).as_expr() for j in (5,6,7)]
rs=[s.Poly(s.rem(j,G,X),X) for j in Js]
M=s.Matrix([[j.subs(X,x) for j in Js]]+[[r.nth(k) for r in rs] for k in (2,1,0)])
D=[]
for c in combinations(range(4),3):
 f=s.Poly(s.expand(M[list(c),:].det()),a,x).clear_denoms()[1].primitive()[1]
 xs=min(j for (_,j),_ in f.terms())
 D.append(s.cancel(f.as_expr()/x**xs))
assert [ (s.degree(g,a),s.degree(g,x)) for g in D] == [(5,15)]*4
assert [ s.degree(j,X) for j in Js ] == [5,6,7]
R=[s.Poly(s.resultant(D[0],g,a),x).primitive()[1] for g in D[1:3]]
assert [r.degree() for r in R]==[150,150]
F=s.gcd(*R)
xs=min(j for (j,),_ in F.terms())
assert xs==25
F=s.Poly(s.cancel(F.as_expr()/x**xs),x).primitive()[1]
assert F.degree()==75 and sorted((g.degree(),e) for g,e in s.factor_list(F)[1])==[(15,1),(60,1)]
LC=[s.Poly(s.Poly(d,a).LC(),x) for d in D]
assert all(l.degree()==15 and s.gcd(F,l).degree()==0 for l in LC)
print('exact lower: projections 150/150, common x^25 times primitive degree 75 (15+60)')
U=s.integrate(G,(X,Y,1)).subs(Y,X).expand()
def subF(K,p,pol):
 f=s.Poly(pol,x)
 return sum((int(c.p)*pow(int(c.q),-1,p)%p)*K.generator**i for (i,),c in f.terms())
def atF(K,p,pol):
 return s.Poly.from_list([subF(K,p,f) for f in s.Poly(pol,a).all_coeffs()],gens=a,domain=K)
def eval2(K,p,pol,av):
 f=atF(K,p,pol)
 return sum(c*av**d for (d,),c in f.rep.to_dict().items())
def pX(K,p,q,av):
 return s.Poly.from_list([eval2(K,p,c,av) for c in s.Poly(q,X).all_coeffs()],gens=X,domain=K)
def pdiv(K,A,B):
 A=list(A); Q=[K.zero]*max(0,len(A)-len(B)+1)
 while len(A)>=len(B):
  k=len(A)-len(B); v=A[-1]/B[-1]; Q[k]=v
  for j,c in enumerate(B): A[k+j]-=v*c
  while A and A[-1]==K.zero: A.pop()
 return Q,A
def pgcd(K,A,B):
 while B:
  A,B=B,pdiv(K,A,B)[1]
 return [z/A[-1] for z in A] if A else []
def asc(K,P):
 d=P.rep.to_dict()
 return [d.get((i,),K.zero) for i in range(int(P.degree())+1)] if not P.is_zero else []

def pp(f,n,m):
 ans=s.Poly(1,x,modulus=f.get_modulus())
 while n:
  if n&1: ans=(ans*f).rem(m)
  f=(f*f).rem(m)
  n//=2
 return ans

def irreducible(f,p):
 n=f.degree()
 v=s.Poly(x,x,modulus=p).rem(f); w=v
 checks={n//q for q in s.factorint(n)}
 for k in range(1,n+1):
  w=pp(w,p,f)
  if k in checks: assert s.gcd(w-v,f).degree()==0
 assert w==v

p=17
Fp=s.Poly(F,x,modulus=p)
assert Fp.degree()==75 and Fp.LC()%p
assert s.gcd(Fp,s.Poly(LC[0],x,modulus=p)).degree()==0
assert all(s.Poly(j,X).LC()%p for j in Js)
unit,fac=Fp.factor_list()
assert s.prod(f**e for f,e in fac)*unit==Fp
assert [(f.degree(),e) for f,e in fac]==[(n,1) for n in [1,1,1,3,3,4,4,7,51]]
table=[]
pairs=[(i,j,M.row(i).cross(M.row(j))) for i,j in combinations(range(4),2)]
for f,e in fac:
 irreducible(f,p)
 K=Ext(f.monic())
 ds=[atF(K,p,z) for z in D]
 live=[i for i,z in enumerate(ds) if z.degree()==5]
 assert live and live[0]==0
 h=asc(K,ds[0])
 for z in ds[1:]: h=pgcd(K,h,asc(K,z))
 assert len(h)==2
 av=-h[0]/h[1]
 assert all(eval2(K,p,z,av)==K.zero for z in D)
 for i,j,c in pairs:
  if eval2(K,p,c[2],av)!=K.zero: break
 else: raise AssertionError("no degree-seven cross pivot")
 assert (i,j)==(0,1)

 P=pX(K,p,sum(t*g for t,g in zip(c,Js)),av)
 gn=pX(K,p,G,av)
 xx=s.Poly.from_list([K.one,-K.generator],gens=X,domain=K)
 assert P.degree()==7 and gn.degree()==3 and xx.degree()==1
 Q,r=pdiv(K,asc(K,P),asc(K,gn*xx))
 assert len(Q)==4 and Q[-1]!=K.zero
 if r:
  table.append((f.degree(),live[0],(i,j),"division",len(r)-1))
  continue
 up=asc(K,pX(K,p,U,av))
 assert len(up)==5 and up[-1]!=K.zero
 H=pgcd(K,Q,up)
 assert H==[K.one]
 table.append((f.degree(),live[0],(i,j),"upper",0))
assert sum(z[3]=="division" for z in table)==4
assert sum(z[3]=="upper" for z in table)==5
print('p=17 all algebraic fibres (degree, unit input, pivot, exit, remainder/gcd degree):')
print(table)
