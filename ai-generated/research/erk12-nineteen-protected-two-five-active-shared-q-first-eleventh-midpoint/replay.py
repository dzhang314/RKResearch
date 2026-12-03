import sympy as s
z,r,X=s.symbols('z r X')
P=3*z*z-15*z+20
S5=lambda v:-(v*(z-2)**2+z*z-7*z+12)/P
D=lambda v:S5(v)+(3+z+r)/5
K=X*(X-2)*(X-z)
Q=-2*(3*z*z-9*z+4)*X*X+(9*z**3-21*z*z-8*z+20)*X-18*z**3+66*z*z-60*z
Bstar=lambda x:(x*x*(x-2)*(x-z)*Q.subs(X,x)/(12*P))
Mr=s.factor(-Bstar(r)/D(r))
C=s.factor(K.subs(X,r)**2/(2*Mr))
V=s.factor(r+r*(r-1)*(2*z+1-3*r-5*C))
tau=s.factor(V*(r-2)*(r-z)/Mr)
A0=-(C-tau*(X-r))*Q-6*P*D(X)*(X-2)*(X-z)
J0=-D(X)*(s.diff(K,X)+5*C*(X-1))+tau*X*Q/(12*P)+5*tau*D(X)*(X-r)*(X-1)
A=s.Poly(s.cancel(A0/(X-r)),X)
B=s.Poly(s.cancel(J0/(X-r)),X)
H=s.Poly(D(X)*(X-1),X)

Z0=s.Poly(s.cancel(((X-r)*(X-1)*(C-tau*(X-r))-J0)/(X-r)),X)
assert A.degree()==Z0.degree()==2
An=s.Poly(s.fraction(s.factor(A.as_expr()))[0],X,z,r).primitive()[1].as_expr()
Zn=s.Poly(s.fraction(s.factor(Z0.as_expr()))[0],X,z,r).primitive()[1].as_expr()
assert s.Poly(An,z,r,X).degree_list()==s.Poly(Zn,z,r,X).degree_list()==(8,4,2)
import flint
c=flint.fmpz_mpoly_ctx.get(("z","r","x"),"lex")
f=lambda p:c.from_dict({m:int(k) for m,k in s.Poly(p,z,r,X).terms()})
F=f(An).resultant(f(Zn),"x")

v=s.symbols("v")
D4=lambda Y:66*Y**4-132*Y**3+84*Y**2-18*Y+1
H4=s.Poly(s.cancel(X**4*D4(v/(2*X))),v,X).clear_denoms()[1].as_expr()
Q4=s.Poly(s.cancel((8*H4.subs(v,z)-z**2*P*H4.subs(v,2))/(z-2)),X,z).primitive()[1].as_expr()
assert f(Q4).degrees()==(3,0,4)
proj=[f(a).resultant(f(Q4),"x") for a in (An,Zn)]
assert [p.degrees() for p in proj]==[(38,16,0)]*2

Jr=s.integrate(E if 'E' in globals() else (X-r)*(X-1)*K,(X,0,r))
Qr=s.Poly(s.fraction(s.factor(2*r*D(r)*H4.subs(v,r)-3*Jr*H4.subs(v,2)))[0],z,r,X).primitive()[1].as_expr()
MR=f(An).resultant(f(Qr),"x")
assert f(Qr).degrees()==(3,6,4) and MR.degrees()==(38,28,0)
sheets={int(q.degrees()[1]):q for q,m in F.factor()[1] if q.degrees()[1]>=3}
assert set(sheets)=={3,12}
Z3=9*z**3-39*z*z+50*z-12
H=9*z*z-46*z+60
exp={3:(z-4)*(3*z-5)**4*Z3**4*P**12*(z-3)**16*H**16*(z-2)**28*z**30,
     12:(3*z-5)**24*Z3**12*P**36*(z-3)**48*H**48*(z-2)**96*z**120}
assert s.discriminant(P,z)<0 and s.discriminant(H,z)<0
import flint
for S,m in F.factor()[1]:
 if S.degrees()[1]<3:continue
 PP=[S.resultant(a,"r") for a in proj+[MR]]
 assert all(PP)
 gg=PP[0].gcd(PP[1]).gcd(PP[2])
 d=int(S.degrees()[1])
 assert tuple(int(p.degrees()[0]) for p in PP)=={3:(202,202,280),12:(768,768,1032)}[d]
 target=f(exp[d])
 assert gg.degrees()==target.degrees()==gg.gcd(target).degrees()
 print("midpoint outer projections",d,[int(p.degrees()[0]) for p in PP],flush=True)

grd=f(s.factor(r*(r-1)*(r-2)*(r-z)*Q.subs(X,r)*s.fraction(s.factor(D(r)))[0]))
for Zpol,expect in [(3*z-5,(1,3)),(Z3,(1,3)),(z-3,(2,6)),(z-4,(1,0))]:
 pp=s.Poly(Zpol,z,domain=s.QQ)
 if pp.degree()==1:
  K0=s.QQ; zz=-pp.rep.to_list()[1]/pp.rep.to_list()[0]
 else:
  assert pp.is_irreducible
  K0=s.QQ.algebraic_field(s.CRootOf(pp,0)); zz=K0.unit
 def obs(q):
  a=[K0.zero]*(int(q.degrees()[1])+1)
  zs=[zz**i for i in range(int(q.degrees()[0])+1)]
  for (i,j,k),v in q.to_dict().items():
   assert not k
   a[int(j)]+=K0.convert(int(v))*zs[int(i)]
  return s.Poly.from_list(list(reversed(a)),r,domain=K0)
 G0=obs(grd)
 for d,expected in zip((3,12),expect):
  g=obs(sheets[d])
  for M in proj+[MR]:
   g=g.gcd(obs(M))
  assert g.degree()==expected
  if Zpol != z-4:
   assert g.gcd(G0.rem(g)**max(1,g.degree())).degree()==g.degree()
  elif d==3:
   assert g.monic().as_expr()==r-8
   p=s.Poly(An.subs({z:4,r:8}),X)
   for ff in (Zn,Q4,Qr):
    p=p.gcd(s.Poly(ff.subs({z:4,r:8}),X))
   assert p.monic().as_expr()==X
  print("midpoint fibre",Zpol,d,expected,flush=True)
print("all midpoint 10/11 possibilities excluded")
