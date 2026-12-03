#!/usr/bin/env python3
"""Characteristic-zero finite projection certificate; no factor search in the final variable."""
from functools import reduce
from math import gcd
import sympy as s
import flint

z,r,t,x,Y=s.symbols("z r t x Y")
P=3*z*z-15*z+20
S5=lambda X:-(X*(z-2)**2+z*z-7*z+12)/P
La=lambda X:5*S5(X)+3+z
D=lambda X:(r+La(X))/5
K=lambda X:X*(X-2)*(X-z)
Er=lambda X:(X-1)*K(X)
E=lambda X:(X-r)*Er(X)
J=lambda p:s.integrate(s.expand(p),Y)
Br=J(Er(Y))
B1=J(Y*Er(Y))
Bstar=B1+La(Y)*Br
Q=s.factor(12*P*Bstar/(Y**2*(Y-2)*(Y-z)))
Mr=s.factor(-Bstar.subs(Y,r)/D(r))
C=s.factor(K(r)**2/(2*Mr))
V=s.factor(r+r*(r-1)*(2*z+1-3*r-5*C))
tau=s.factor(V*(r-2)*(r-z)/Mr)
A0=s.factor(-(C-(x-r)*tau)*Q.subs(Y,x)-6*P*D(x)*(x-2)*(x-z))
A=s.factor(A0/(x-r))
a2,a_den=s.fraction(A)
a2=s.Poly(a2,z,r,x).primitive()[1].as_expr()
assert (s.degree(a2,z),s.degree(a2,r),s.degree(a2,x))==(8,4,2)
assert not a_den.has(x)
assert s.cancel(A0.subs(x,r))==0

D5=lambda v:132*v**5-330*v**4+300*v**3-120*v*v+20*v-1
marker1=s.factor(8*D5(z*t)-z*z*P*D5(2*t))
marker2=s.factor(r*D(r)*D5(r*t)-s.Rational(3,2)*J(E(Y)).subs(Y,r)*D5(2*t))
f1=next(f for f,m in s.factor_list(s.fraction(marker1)[0])[1] if s.degree(f,t)>0)
f2=next(f for f,m in s.factor_list(s.fraction(marker2)[0])[1] if s.degree(f,t)>0)
assert s.cancel(marker1-f1*(z-2))==0
assert s.cancel(marker2-f2*r*(r-2)/(40*P))==0
St=s.resultant(f1,f2,t)
M20=next(f for f,m in s.factor_list(St)[1] if s.degree(f,r)==20)
assert not s.cancel(St/((z-r)**5*M20)).free_symbols
assert (s.degree(M20,z),s.degree(M20,r))==(30,20)
assert (s.degree(f1,t),s.degree(f2,t),s.degree(f2,r))==(5,5,5)

Zold=x*D(x)*D5(t*x)-s.Rational(3,2)*J(E(Y)).subs(Y,x)*D5(2*t)
Z=s.cancel(120*P*Zold/x)
Zq=s.div(Z,(x-2)*(x-z)*(x-r),x)[0]
assert tuple(s.degree(Zq,v) for v in (z,r,x,t))==(5,3,3,5)
assert s.cancel(s.diff(Zold,x).subs(x,0)+D(0))==0
assert s.cancel(Zold.subs(x,1)-D(1)*D5(t)+s.Rational(3,2)*J(E(Y)).subs(Y,1)*D5(2*t))==0
assert s.cancel(D(1).subs(r,1)-z*(3*z*z-13*z+15)/(5*P))==0
assert s.discriminant(3*z*z-13*z+15,z)==-11


ctx=flint.fmpz_mpoly_ctx.get(("z","r","t","x"),"lex")
def fp(f):
    return ctx.from_dict({m:int(c) for m,c in s.Poly(f,z,r,t,x).terms()})
def prim(f):
    content=reduce(gcd,(abs(int(c)) for c in f.to_dict().values()))
    return ctx.from_dict({m:int(c)//content for m,c in f.to_dict().items()})
def un(F,index=0):
    cs=[0]*(F.degrees()[index]+1)
    for mon,c in F.to_dict().items():
        assert all(v==0 for j,v in enumerate(mon) if j!=index)
        cs[mon[index]]=int(c)
    return flint.fmpz_poly(cs)


from hashlib import sha256
def digest(G):
    return sha256(",".join(map(str,G.coeffs())).encode()).hexdigest()

def direct():
    U=fp(f2).resultant(R3,"r")
    assert U.degrees()==(206,0,140,0)
    uc,uf=U.factor()
    big,bp=next((f,m) for f,m in uf if f.degrees()[2]==110)
    assert big.degrees()==(149,0,110,0) and bp==1
    small=z**18*(z-2)**9*(z-3)**6*(2*z-5)**6*(3*z-5)**6*(9*z*z-46*z+60)**6*t**30
    assert U==uc*fp(small)*big
    mp=un(fp(f1).resultant(big,"t"))
    assert mp.degree()==1030
    _,mf=mp.factor()
    factors={(0,1):91,(-1,1):8,(-2,1):30,(20,-15,3):16,(40,-10,1):5,(-4,-6,3):6}
    assert {tuple(map(int,f.coeffs())):m for f,m in mf if f.degree()<=2}==factors
    facts={f.degree():f for f,m in mf if f.degree()>2}
    assert sorted(facts)==[131,150,566] and all(m==1 for f,m in mf if f.degree()>2)
    assert digest(facts[150])=="2706a57077633c45178009dc384394e80616c54fa87328c0b0d59fce2fd54069"
    return big,facts

R3=prim(fp(a2).resultant(fp(Zq),"x"))
assert R3.degrees()==(34,18,10,0)

if __name__=="__main__":
 big,facts=direct()
 for degree,G in sorted(facts.items()):
    print("projected factor",degree,"ascending coefficient SHA256",digest(G),flush=True)
 def specialize(F,zz):
     ctx_rt=flint.fmpz_mpoly_ctx.get(("r","t"),"lex")
     a,b=int(s.numer(zz)),int(s.denom(zz)); deg=F.degrees()[0]
     cs={}
     for (j,k,l,m),c in F.to_dict().items():
         assert not m
         cs[(k,l)]=cs.get((k,l),0)+int(c)*a**j*b**(deg-j)
     return ctx_rt.from_dict(cs)
 for zz,kill,expect in [(s.S(3),(4,6),110),(s.Rational(5,3),(0,3),125),(s.Rational(5,2),(0,0),115)]:
  aa,bb,cc=[specialize(f,zz) for f in (fp(f1),fp(f2),R3)]
  def un2(K,i=1):
     co=[0]*(K.degrees()[i]+1)
     for mon,c in K.to_dict().items():
       assert all(v==0 for j,v in enumerate(mon) if j!=i)
       co[mon[i]]=int(c)
     return flint.fmpz_poly(co)
  R,T=cc.context().gens()
  if kill[1]:
     cc,rem=divmod(cc,(R-kill[0])**kill[1])
     assert rem.is_zero()
  res=bb.resultant(cc,"r")
  assert res.degrees()==(0,expect) and un2(aa).gcd(un2(res)).degree()==0
  print('fixed z',zz,'projection degree',expect,'characteristic-zero gcd 1',flush=True)

 def approx_spec(F,zfield):
     deg=F.degrees()[2]
     # convert exact integral coefficients in one algebraic z-field
     K=s.QQ.algebraic_field(zfield)
     aa=K.from_sympy(zfield)
     ss=[K.zero]+[K.zero]*deg
     pp=[K.one]
     for j in range(F.degrees()[0]):pp.append(pp[-1]*aa)
     for (j,k,l,m),c in F.to_dict().items():
         assert not k and not m
         ss[l]+=K(int(c))*pp[j]
     return s.Poly.from_list(list(reversed(ss)),t,domain=K)

 assert s.Poly(3*z*z-6*z-4,z).is_irreducible
 zz=s.CRootOf(3*z*z-6*z-4,0)
 Fp=approx_spec(fp(f1),zz)
 bp=approx_spec(big,zz)
 assert (Fp.degree(),bp.degree())==(5,110)
 assert s.gcd(Fp,bp).monic()==s.Poly(t,t,domain=Fp.domain)
 assert s.gcd(Fp.exquo(s.Poly(t,t,domain=Fp.domain)),bp).degree()==0
 print('quadratic fixed z: exact characteristic-zero common t is only 0',flush=True)
