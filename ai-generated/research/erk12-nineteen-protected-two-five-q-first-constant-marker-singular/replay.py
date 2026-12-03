import sympy as s
x,X,t=s.symbols('x X t')
D5=lambda v:132*v**5-330*v**4+300*v**3-120*v*v+20*v-1
R=s.Rational
dz=D5(2*t)
scale=4*D5(3*t)-9*dz
mr=s.factor(-R(8,3)*D5(4*t)/dz-R(112,3))
C=32/mr
V=-56-60*C
tau=V*C/16
A=s.factor((C-(x-4)*tau)*(4*x-9)+3*(x-2)*(x-3))
E=X*(X-1)*(X-2)*(X-3)*(X-4)
JE=s.integrate(E,(X,0,x))
D=-(x-4)/2
Wx=s.factor(-JE/D)
assert Wx==x*x*(x-4)*(2*x*x-8*x+9)/6
B=s.factor((x*D5(t*x)+R(3,2)*Wx*dz)/x)
an,den=s.fraction(A)
witness=s.Poly(dz*s.fraction(mr)[0],t)
assert s.rem(witness.as_expr()**3,den,t)==0
res=s.resultant(an,B,x)
assert tuple(s.degree(p,v) for p,v in [(an,x),(B,x),(scale,t),(res,t)])==(2,5,5,60)
assert s.gcd(res,scale)==1
print('singular physical9: exact padded degree 60, characteristic-zero gcd 1',flush=True)

from hashlib import sha256
import sympy as s
import flint

z,x,r,Y,t=s.symbols("z x r Y t")


def D5(y):
    return 132*y**5-330*y**4+300*y**3-120*y*y+20*y-1


P=3*z*z-15*z+20
S5=lambda X:-(X*(z-2)**2+z*z-7*z+12)/P
La=lambda X:5*S5(X)+3+z
D=lambda X:(r+La(X))/5
K=lambda X:X*(X-2)*(X-z)
Er=lambda X:(X-1)*K(X)
E=lambda X:(X-r)*Er(X)
J=lambda p:s.integrate(s.expand(p),Y)
Br=J(Er(Y)); B1=J(Y*Er(Y))
Q=s.factor((B1+La(Y)*Br)/(Y*Y*(Y-2)*(Y-z))*12*P)
S2=s.Poly(s.resultant(Q,s.fraction(s.factor(D(Y)))[0],Y),z,r).primitive()[1].as_expr()
assert (s.degree(S2,z),s.degree(S2,r))==(8,2)
marker1=s.factor(8*D5(z*t)-z*z*P*D5(2*t))
marker2=s.factor(r*D(r)*D5(r*t)-s.Rational(3,2)*J(E(Y)).subs(Y,r)*D5(2*t))
f1=next(f for f,m in s.factor_list(s.fraction(marker1)[0])[1] if s.degree(f,t)>0)
f2=next(f for f,m in s.factor_list(s.fraction(marker2)[0])[1] if s.degree(f,t)>0)
assert s.cancel(marker1/f1-(z-2))==0
assert s.cancel(marker2/f2-r*(r-2)/(40*P))==0
St=s.resultant(f1,f2,t)
M20=next(f for f,m in s.factor_list(St)[1] if s.degree(f,r)==20)
assert not s.cancel(St/((z-r)**5*M20)).free_symbols
A=s.Poly(s.resultant(S2,M20,r),z)
assert A.degree()==205
G150=next(g for g,m in s.factor_list(A.as_expr())[1] if s.degree(g,z)==150)
fac=z**15*(z-2)**20*(z-3)**5*(3*z-5)**5*(9*z*z-46*z+60)**5*G150
assert not s.cancel(A.as_expr()/fac).free_symbols
assert s.discriminant(9*z*z-46*z+60,z)==-44
for zz,g in [(3,r-4),(s.Rational(5,3),r)]:
    gg=s.Poly(s.gcd(S2.subs(z,zz),M20.subs(z,zz)),r).monic().as_expr()
    assert gg==g
assert s.cancel(D(4).subs({z:3,r:4}))==0
Gco=list(map(int,reversed(s.Poly(G150,z).all_coeffs())))
digest=sha256(",".join(map(str,Gco)).encode()).hexdigest()
assert digest=="2706a57077633c45178009dc384394e80616c54fa87328c0b0d59fce2fd54069"
assert tuple(s.degree(f,v) for f,v in ((f1,t),(f2,t),(M20,r),(M20,z)))==(5,5,20,30)
rS=(z-2)*(3*z-5)/(2*z-5)
sing=s.factor(J(E(Y)).subs(Y,r).subs(r,rS))
assert sing==(z-3)*(z-2)**3*(3*z-5)**3*(z*z-6*z+10)*(9*z*z-46*z+60)/(12*(2*z-5)**6) or s.cancel(sing-(z-3)*(z-2)**3*(3*z-5)**3*(z*z-6*z+10)*(9*z*z-46*z+60)/(12*(2*z-5)**6))==0

def epr(p):
 ff=flint.nmod_poly(Gco,p)
 if ff.degree()!=150:return ['G leader']
 _,fac=ff.factor()
 if any(m!=1 for g,m in fac):return ['squarefree']
 out=[]
 for gg,_ in fac:
  CJ=flint.fq_default_ctx(modulus=flint.fmpz_mod_poly_ctx(p)(list(map(int,gg.coeffs()))),var='z',fq_type='FQ_NMOD',check_modulus=False)
  CC=flint.fq_default_poly_ctx(CJ);z0=CJ.gen()
  c=lambda j:CJ(int(j)%p)
  def tos(v,w,ind=0):
   h=s.Poly(v,z,r,t); l=[CJ.zero()]*(h.degree((z,r,t)[ind])+1)
   for (k,j,i),a in h.terms():
    m=(k,j,i)[ind]
    l[m]+=c(a)*z0**k*(w**j if ind==2 else CJ.one()) # ind=1 is r, ind=2 t
   return CC(l)
  RR,MM=tos(S2,CJ.zero(),1),tos(M20,CJ.zero(),1)
  if (RR.degree(),MM.degree())!=(2,20):return ['r leader',gg.degree(),RR.degree(),MM.degree()]
  rg=RR.gcd(MM)
  if rg.degree()!=1:return ['r gcd',gg.degree(),rg.degree()]
  r0=-rg[0]/rg[1]
  p0=3*z0*z0-15*z0+20
  if (z0*(z0-2)*r0*(r0-2)*(r0-1)*(r0-z0)*p0).is_zero():return ['fixed guards',gg.degree()]
  SS=lambda x:-(x*(z0-2)**2+z0*z0-7*z0+12)/p0
  DD=lambda x:(r0+5*SS(x)+3+z0)/5
  x0=(p0*(r0+3+z0)-5*(z0*z0-7*z0+12))/(5*(z0-2)**2)
  if (x0*(x0-2)*(x0-z0)*(x0-r0)*DD(r0)).is_zero():return ['x/ old guards',gg.degree()]
  KK=lambda x:x*(x-2)*(x-z0)
  BB=lambda x:x**5/c(5)-(3+z0)*x**4/c(4)+(2+3*z0)*x**3/c(3)-z0*x*x
  B1B=lambda x:x**6/c(6)-(3+z0)*x**5/c(5)+(2+3*z0)*x**4/c(4)-2*z0*x**3/c(3)
  BS=lambda x:B1B(x)+(5*SS(x)+3+z0)*BB(x)
  m0=-BS(r0)/DD(r0)
  if m0.is_zero():return ['old M',gg.degree()]
  CS=KK(r0)**2/(2*m0)
  vs=r0+r0*(r0-1)*(2*z0+1-3*r0-5*CS)
  tau=vs*(r0-2)*(r0-z0)/m0
  xden=(CS-(x0-r0)*tau)*2
  if xden.is_zero():return ['new leader',gg.degree()]
  W=KK(x0)**2/xden+5*BB(x0)
  u,v=tos(f1,r0,2),tos(f2,r0,2)
  if (u.degree(),v.degree())!=(5,5):return ['t leader',gg.degree(),u.degree(),v.degree()]
  tt=u.gcd(v)
  if tt.degree()!=1:return ['t gcd',gg.degree(),tt.degree()]
  t0=-tt[0]/tt[1]
  ww=x0*D5(x0*t0)+c(3)*W*D5(2*t0)/c(2)
  if ww.is_zero():return ['third zero',gg.degree()]
  out.append((gg.degree(),int(ww.norm())))
 return out



expect={
 13:[(3,9),(6,9),(7,1),(17,9),(24,1),(28,8),(65,11)],
 19:[(2,7),(13,5),(14,13),(52,14),(69,2)],
 31:[(2,2),(148,23)],
}
print("constant Q, singular physical10: exact degree-150 SHA256",digest,flush=True)
for p,out in expect.items():
 assert epr(p)==out
 print(p,out,flush=True)
