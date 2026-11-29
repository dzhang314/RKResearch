import sys,time, sympy as Z, itertools as it
p,q,w,x=Z.symbols('p q w x')
def F(f):
 return sum(c/Z.Integer(i+1) for (i,),c in Z.Poly(f,x).terms())
def J(f):
 return sum(c*x**(i+1)/Z.Integer(i+1) for (i,),c in Z.Poly(f,x).terms())
def clr(f): return Z.Poly(f,p,q,domain=Z.QQ).clear_denoms()[1].primitive()[1].as_expr()
Up=x*x*(x-p)**2; Hp=J(Up); Uq=(1-x)**2*(x-q)**2
W=Z.cancel(F((x*Up-Hp)*Uq)/F(Up*Uq)); N,D=Z.fraction(W)
rows=[]
for k in range(3):
 vals=[Z.expand(D*F(x**(k+j+1)*(1-x)*(x-p)*(x-q)*x)-N*F(x**(k+j+1)*(1-x)*(x-p)*(x-q))) for j in range(3)]
 den=Z.ilcm(*(Z.Poly(f,p,q,domain=Z.QQ).clear_denoms()[0] for f in vals))
 rows.append([Z.expand(den*f) for f in vals])
vals=[F(Hp*(1-x)*(x-q)*x**j) for j in range(3)]
den=Z.ilcm(*(Z.Poly(f,p,q,domain=Z.QQ).clear_denoms()[0] for f in vals))
rows.append([Z.expand(den*f) for f in vals])
A=Z.Matrix(rows)
dets=[clr(Z.expand(A.extract(indices,range(3)).det(method='domain-ge'))) for indices in it.combinations(range(4),3)]
print('W',W,flush=True)
print('factors',[[(Z.degree(g,p),Z.degree(g,q),a) for g,a in Z.factor_list(h)[1]] for h in dets],flush=True)
# For determinant 0 and the other minors, resultants in q; print projected gcd.
from functools import reduce
t=time.monotonic()
rr=[]
for h in dets[1:]:
 rr.append(Z.resultant(dets[0],h,q)); print('resultant deg',Z.degree(rr[-1],p),round(time.monotonic()-t),flush=True)
c=reduce(Z.gcd,rr)
print('gcd factors',[(Z.degree(f,p),m, str(f) if Z.degree(f,p)<7 else '-') for f,m in Z.factor_list(c)[1]],flush=True)
cr=Z.Matrix(rows[0]).cross(Z.Matrix(rows[1]))
def remQQ(f,mod):
 return Z.rem(f,mod,p)
Ds=Z.factor_list(c)[1]
sub=Z.subresultants(dets[0],dets[1],q)
for mod,power in Ds:
 def reduceq(h):
  return Z.Poly.from_dict({i:remQQ(c,mod) for i,c in Z.Poly(h,q).terms()},q)
 print('factor',Z.degree(mod,p),'subdegs',[reduceq(h).degree() for h in sub],flush=True)
 # exactly determine if a generic field-root gives a unique q using finite primed computations
 print('D and N resultant factor?',Z.rem(Z.resultant(D,N,q),mod,p)==0,flush=True)
# The degree-eight component has a common-zero of N,D. Account for multiplicities.
P8=Ds[0][0]; P57=Ds[1][0]
def cmodq(f,mod):
 return Z.Poly.from_dict({i:Z.rem(k,mod,p) for i,k in Z.Poly(f,q).terms()},q).as_expr()
K=cmodq(sub[-3],P8)
K=cmodq(K*Z.invert(Z.Poly(K,q).LC(),P8,p),P8)
base=cmodq(Z.prem(D**2,K,q),P8)
print('P8 D2 remainder zero?',base==0,flush=True)
# Irreducibility, exact triangular q, quadratic-kernel rank, real root count.
assert [(Z.degree(d,p),m) for d,m in Ds]==[(8,6),(57,1)]
assert Z.Poly(P57,p).is_irreducible and Z.Poly(P8,p).is_irreducible
assert base==0
K57=cmodq(sub[-2],P57)
assert Z.degree(K57,q)==1 and Z.gcd(Z.Poly(K57,q).LC(),P57)==1
ap,bp=70,40
assert int(P57.subs(p,ap))%101==0
# cmodq took rational remainders; reduction must keep the rational units.
def mod101(c):
 a,b=Z.fraction(Z.cancel(c))
 assert int(b)%101
 return int(a)*pow(int(b),-1,101)%101
assert mod101(K57.subs({p:ap,q:bp}))==0
assert mod101(Z.Poly(K57,q).LC().subs(p,ap))
assert [mod101(f.subs({p:ap,q:bp})) for f in cr]==[6,58,56]
roots=Z.Poly(P57,p).intervals(eps=Z.Rational(1,10**9))
assert len(roots)==9 and all(k==1 for _,k in roots)
print('ordered real p clocks (rational-isolated):',
      [round(float((lo+hi)/2),8) for (lo,hi),k in roots])
print('At valid split residue p,q=(70,40) mod 101: null vector cofactors 6,58,56.')
