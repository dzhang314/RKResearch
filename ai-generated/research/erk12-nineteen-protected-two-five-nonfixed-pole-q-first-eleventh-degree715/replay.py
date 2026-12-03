
"""Exact FLINT projection and modular fibers for the regular q-first eleventh peer."""
import hashlib
import sympy as s
z,x,r,Y=s.symbols("z x r Y")
P=3*z*z-15*z+20
S5=lambda X:-(X*(z-2)**2+z*z-7*z+12)/P
La=lambda X:5*S5(X)+3+z
D=lambda y:(r+La(y))/5
K=lambda x:x*(x-2)*(x-z)
Er=lambda x:(x-1)*K(x)
E=lambda x:(x-r)*Er(x)
J=lambda p:s.integrate(s.expand(p),Y)
Br=J(Er(Y));B1=J(Y*Er(Y))
Q=s.factor((B1+La(Y)*Br)/(Y*Y*(Y-2)*(Y-z))*12*P)
Bstar=lambda y: y*y*(y-2)*(y-z)*Q.subs(Y,y)/(12*P)
Mr=s.factor(-Bstar(r)/D(r))
C=s.factor(K(r)**2/(2*Mr))
V=s.factor(r+r*(r-1)*(2*z+1-3*r-5*C))
T=s.factor(V*(r-2)*(r-z)/Mr)
A0=s.factor(-(C-(x-r)*T)*Q.subs(Y,x)-6*P*D(x)*(x-2)*(x-z))
A=s.factor(A0/(x-r))
A_num=s.fraction(A)[0]; A_den=s.fraction(A)[1]
D1=D(1);U=s.factor(1+5*D1-r)
B=s.factor((C-U*T)*(x-r)*(x-1)*D(x)-D1*(T*x*Q.subs(Y,x)/(12*P)-(s.diff(K(x),x)+5*C*(x-1))*D(x)))
B_num=s.fraction(B)[0]; B_den=s.fraction(B)[1]
facA=next(f for f,m in s.factor_list(A_num)[1] if s.degree(f,x)>0)
facB=next(f for f,m in s.factor_list(B_num)[1] if s.degree(f,x)>1)
assert not s.cancel(A_num/facA).free_symbols
assert not s.cancel(B_num/((x-r)*facB)).free_symbols
assert s.cancel(A0.subs(x,r))==0 and s.cancel(B.subs(x,r))==0
R=s.resultant(facA,facB,x)

t=s.symbols("t")
D5=lambda y:132*y**5-330*y**4+300*y**3-120*y*y+20*y-1
marker1=s.factor(8*D5(z*t)-z*z*(z-1)*P*D5(2*t))
bor=s.factor(J(E(Y)).subs(Y,r))
marker2=s.factor(r*D(r)*D5(r*t)-s.Rational(3,2)*(r-1)*bor*D5(2*t))
f1=next(f for f,m in s.factor_list(s.fraction(marker1)[0])[1] if s.degree(f,t)>0)
f2=next(f for f,m in s.factor_list(s.fraction(marker2)[0])[1] if s.degree(f,t)>0)
assert s.cancel(marker1/f1-(2-z))==0
assert s.cancel(marker2/f2+r*(r-2)/(40*P))==0
St=s.resultant(f1,f2,t)

S16=next(f for f,m in s.factor_list(R)[1] if s.degree(f,r)==16)
S2=next(f for f,m in s.factor_list(R)[1] if s.degree(f,r)==2)
assert not s.cancel(R/(z*S2*S16)).free_symbols
M20=next(f for f,m in s.factor_list(St)[1] if s.degree(f,r)==20)
assert not s.cancel(St/((z-r)**5*M20)).free_symbols

import flint
ctx=flint.fmpz_mpoly_ctx.get(('z','r'),'lex')
def mp(poly):
 return ctx.from_dict({m:int(c) for m,c in s.Poly(poly,z,r).terms()})
Rbig=mp(S16).resultant(mp(M20),'r')
u=flint.fmpz_poly([int(Rbig.to_dict().get((i,0),0)) for i in range(Rbig.degrees()[0]+1)])
coeff,facs=u.factor()

assert u.degree()==1020
F715=next(g for g,m in facs if g.degree()==715 and m==1)
guard_factors={(0,1):105,(-3,1):35,(-5,3):35,(-2,1):40,
               (15,-13,3):10,(60,-46,9):35}
assert {tuple(map(int,g.coeffs())):m for g,m in facs if g!=F715}==guard_factors
assert s.discriminant(3*z*z-13*z+15,z)==-11
assert s.discriminant(9*z*z-46*z+60,z)==-44
for zz,g in [(3,(r-4)**5),(s.Rational(5,3),r**4)]:
  assert s.Poly(s.gcd(S16.subs(z,zz),M20.subs(z,zz)),r).monic().as_expr()==s.expand(g)
digest=hashlib.sha256(",".join(map(str,F715.coeffs())).encode()).hexdigest()
assert digest=="b071bc9f8e10c466a747e93894d34e348e48adf3f8f633d0a16331a7caaa1fdc"
print("projection sha256",digest,flush=True)
Phif=J(E(Y)).subs(Y,x)
f3=s.fraction(s.together(x*D(x)*D5(x*t)-s.Rational(3,2)*(x-1)*Phif*D5(2*t)))[0]
vars=(z,r,x,t)
def pack(f,ind):
 P0=s.Poly(f,*vars,domain=s.ZZ)
 dd=[[] for _ in range(P0.degree(vars[ind])+1)]
 for m,c in P0.terms():
  dd[m[ind]].append((tuple(m[i] for i in range(4) if i!=ind),int(c)))
 return dd
s16=pack(S16,1);m20=pack(M20,1);aa2=pack(facA,2);bb2=pack(facB,2);u1=pack(f1,3);u2=pack(f2,3);u3=pack(f3,3)

def run(pr):
 ff=flint.nmod_poly([int(c)%pr for c in F715.coeffs()],pr)
 if ff.degree()!=715:return ["degree",ff.degree()]
 _,fac=ff.factor()
 if any(a!=1 for _,a in fac):return ["mult",[(g.degree(),m) for g,m in fac]]
 out=[]
 for fc,_ in fac:
  ffm=flint.fmpz_mod_poly_ctx(pr)([int(c) for c in fc.coeffs()])
  C=flint.fq_default_ctx(modulus=ffm,var='z',fq_type='FQ_NMOD',check_modulus=False)
  CC=flint.fq_default_poly_ctx(C)
  z0=C.gen()
  def powers(a,n):
   arr=[C.one()]
   for j in range(n):arr.append(arr[-1]*a)
   return arr
  def vec(ee,vs):
   arrs=[powers(a,max([m[j] for words in ee for m,c in words],default=0)) for j,a in enumerate(vs)]
   vv=[]
   for words in ee:
    q=C.zero()
    for m,c in words:
     cc=c%pr
     if cc:q+=C(cc)*arrs[0][m[0]]*arrs[1][m[1]]*arrs[2][m[2]]
    vv.append(q)
   return CC(vv)
  rg1=vec(s16,(z0,C.zero(),C.zero()))
  rg2=vec(m20,(z0,C.zero(),C.zero()))
  if rg1.degree()!=16 or rg2.degree()!=20:return ["r lead",fc.degree()]
  Rg=rg1.gcd(rg2)
  if Rg.degree()!=1:return ["r gcd",fc.degree(),Rg.degree()]
  r0=-Rg[0]/Rg[1]
  xg1=vec(aa2,(z0,r0,C.zero()))
  xg2=vec(bb2,(z0,r0,C.zero()))
  if xg1.degree()!=2 or xg2.degree()!=2:return ["x lead",fc.degree()]
  Xg=xg1.gcd(xg2)
  if Xg.degree()!=1:return ["x gcd",fc.degree(),Xg.degree()]
  x0=-Xg[0]/Xg[1]
  tg1=vec(u1,(z0,r0,x0));tg2=vec(u2,(z0,r0,x0));tg3=vec(u3,(z0,r0,x0))
  if (tg1.degree(),tg2.degree(),tg3.degree())!=(5,5,5):return ["t lead",fc.degree()]
  Tg=tg1.gcd(tg2)
  assert Tg.degree()==1
  t0=-Tg[0]/Tg[1]
  val=tg3(t0)
  assert not val.is_zero()
  out.append((fc.degree(),rg1.degree(),rg2.degree(),xg1.degree(),xg2.degree(),
              tg1.degree(),tg2.degree(),tg3.degree(),int(val.norm())))
 return out


expected={29:[5,7,12,18,28,100,152,170,223],47:[3,4,15,99,594]}
norms={29:[2,17,16,22,15,21,15,15,4],47:[28,1,45,1,38]}
for p,degrees in expected.items():
 out=run(p)
 assert [row[0] for row in out]==degrees and sum(row[0] for row in out)==715
 assert [row[-1] for row in out]==norms[p]
 print(p,out,flush=True)
