from sympy.polys.domains import GF
from sympy.polys.rings import ring
from flint import fmpz_mod_poly_ctx

F13=[1,-108,5196,-131016,1641600,-4875744,-142186176,2287896192,-17315502336,79249674240,-229896437760,414295326720,-423930101760,188413378560]
d5=lambda x:132*x**5-330*x**4+300*x**3-120*x*x+20*x-1
def exact_projection(K,t,r):
 R,x,v=ring('x,v',K)
 C=R.drop(x)
 f=x*x*(2-x)
 A,B=d5(2*t),d5(t)
 Hr=2+(3-40*t)*r-2*(4752*t**5-5280*t**4+1800*t**3-240*t*t+1)*r*r-528*t**5*r**3
 kap=Hr/(3*A*r*r*(2-r))
 H=2+(3-40*t)*x-2*(4752*t**5-5280*t**4+1800*t**3-240*t*t+1)*x*x-528*t**5*x**3-3*A*kap*f
 def qdiv(a,b):
  u,e=divmod(a,b)
  assert e==0,(a,b,e)
  return u
 Q=qdiv(H,x-r)* (K(1)/H.coeff(x**3))
 j,e=Q.coeff(R.one),-Q.coeff(x)
 u2=4-2*e+j
 xi=(e-2)/j; gam=20-8*e+3*j
 a=4*H.coeff(x**3)/A
 D=-3*x+(16*B-5*A)/A+12*kap*(x-1)
 m=K(1)/K(3)+(A+4*B)*(x-2)/(3*A)+kap*(x-1)*(x-2)
 P=-4*d5(t*x)/(3*A)
 N=qdiv(12*P+x**3*(3*x*x-15*x+20),x-2)
 assert a!=0 and gam!=0 and u2!=0 and j!=0
 assert Q.evaluate(x,K(1))!=0 and e*e-4*j!=0
 assert D==a*gam/K(8)*(x-r)
 V0=f+8*(x-1)*Q/gam
 assert N==D*V0
 W0=P-m*V0
 T=x*x-(2+xi*v)*x+v
 sec=gam/K(8)
 ecol=(9-5*e+9*j/K(4))*v+j
 chi=v-3*j/K(2)
 Mp=4*(x-1)*ecol/5-v*u2*(x-2)
 Lc=v*((4*sec/K(5))*(x-2)+(gam+2-e)/K(5))-chi*4*(x-1)/5
 KV=(14-3*x*x-3*x)/12+qdiv((x-1)*((3*x-7)*u2+Q),x-2)/(3*u2)
 Dg=3*j*T+D*Lc
 Cp=2*x*(x-2)*ecol+12*v*u2*KV+D*Mp
 Ep=4*v*x*x+a*(x-r)*Mp
 J=(x-1)*Q*a*(x-r)
 Hg=f*Dg+Lc*J
 Hp=f*Cp+(x-1)*Q*Ep
 LB=qdiv(4*v*x*x*D-(2*x*(x-2)*ecol+12*v*u2*KV)*a*(x-r),T)
 B10=3*j*Ep+Lc*LB
 assert B10.degree(x)==2
 L1,L2=-3*x/2,x-2
 R0=f-4*(x-1)*Q/u2
 R1=qdiv((x-1)*(-3*x*(3*x-7)/2+Q*(-K(3)/u2+(K(15)/2+3*(4-e)/u2)*(x-2)/u2)),3*(x-2))
 R2=(x-1)*(3*x-7+Q/u2)/3
 b=(V0*V0-V0*R0)%T
 U=(V0*R1+L1*W0)%T
 V=(V0*R2+L2*W0)%T
 # Scalar-in-x coefficients embedded back into R.
 asc=lambda P,i:R.from_dict({(0,j):c for (l,j),c in P.items() if l==i})
 delta=asc(U,0)*asc(V,1)-asc(U,1)*asc(V,0)
 kn=asc(b,0)*asc(V,1)-asc(b,1)*asc(V,0)
 un=asc(U,0)*asc(b,1)-asc(U,1)*asc(b,0)
 cut=(x-1)*Q*T
 outer=[]
 for I,F in ((Dg,Hg),(Cp,Hp)):
  M0=F*F-F*I*R0
  M1=F*I*R1+L1*I*(P*I-m*F)
  M2=F*I*R2+L2*I*(P*I-m*F)
  Dsq=qdiv(delta*M0-kn*M1-un*M2,cut)
  rr=B10.resultant(Dsq)
  outer.append((Dsq,rr))
 def asR(z):
  return R(z) if not hasattr(z,'ring') else R.from_dict({(0,i):c for (i,),c in z.items()}) if z.ring==C else z
 protect=v*(v-j)*ecol*asR(T.evaluate(x,K(1)))*asR(T.evaluate(x,K(2)))*((2+xi*v)**2-4*v)
 q1=asR(outer[0][1]);q2=asR(outer[1][1])
 ng=q1.gcd(q2)
 sc=delta.gcd(kn).gcd(un)
 old1=asR(Dg.evaluate(x,K(1))).gcd(asR(Cp.evaluate(x,K(1))))
 oldq=asR(Q.resultant(Dg)).gcd(asR(Q.resultant(Cp)))
 ba=2*x**4-10*x**3+18*x*x; bb=-x**4+6*x**3-14*x*x+8*x-4
 mathp=5*e*x*x-4*e*x-6*j*x+6*j-4*x*x*x+2*x*x
 sf1=4*x*x*(x-2)*D+a*(x-r)*mathp
 sf2=j*(xi*ba+bb)*a*(x-r)-20*x**3*(x-2)**2
 rg=sf1.gcd(sf2)
 def strip(v,q):
  gcd=v.gcd(q)
  while not gcd.is_ground:
   v=qdiv(v,gcd)
   gcd=v.gcd(q)
  return v
 assert rg.degree(x)==0
 assert old1.degree(v)==oldq.degree(v)==0
 assert sc.degree(v)==4 and strip(sc,protect).degree(v)==0
 assert [asR(h).degree(v) for H,h in outer]==[17,17]
 assert all((M.degree(x),M.degree(v))==(5,6) for M,h in outer)
 assert ng.degree(v)==17
 result=strip(ng,protect).monic()
 assert [(G.degree(v),m) for G,m in result.factor_list()[1]]==[(4,1)]
 assert asc(B10,2).gcd(result).degree(v)==0
 assert all(j0==1 for i0,j0 in B10)
 return result

from pathlib import Path
from hashlib import sha256
from contextlib import redirect_stdout
from io import StringIO
from sympy import CRootOf, symbols
from sympy.polys.domains import QQ

base=Path(__file__).resolve().parent.parent
old=base/'erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-generic-finite-scales'/'replay.py'
assert sha256((old.parent/'SHA256SUMS').read_bytes()).hexdigest()=='7452359a978a0ffa796766fa828603f42c67e7065e08f25fd7b9268b2109e5d9'
assert sha256(old.read_bytes()).hexdigest()=='60832ed403fee3b42f985bf6d50b88ed2a128916cf5ec74596a08aeb426ea9c3'
srcs=old.read_text().split('\nd=Fcurve.to_dict();p,t0,r0=23,22,6',1)
assert len(srcs)==2
defs=srcs[0]
updates=[
 ("def test(mode,p,t0,k):","def test(mode,p,t0,k,pi0):"),
 ("F=fq_default_ctx(p,2,var='u');Z=fq_default_poly_ctx(F);X=Z.gen()",
  "F=fq_default_ctx(p,24,var='u');Z=fq_default_poly_ctx(F);X=Z.gen()"),
 (" pi=cp/dd\n T=", " pi=F(pi0)\n assert cp==dd==0 and zz==gamma/8 and D==a*gamma*(X-r)/8\n T="),
 (" assert T.gcd(X*(X-1)*(X-2)*Q*D*Jh).degree()==0\n assert X*D-Jh*(zz*(X-2)+gamma/4)==dd*T",
  " assert T.gcd(X*(X-1)*(X-2)*Q).degree()==0\n assert X*D-Jh*(zz*(X-2)+gamma/4)==0"),
 (" y,z=[u for u,n in tr];vy,vz=N(y)/D(y),N(z)/D(z)",
  " y,z=[u for u,n in tr];V0=f(X)+8*(X-1)*Q/gamma\n assert N==D*V0\n vy,vz=V0(y),V0(z)"),
]
for frm,to in updates:
 assert defs.count(frm)==1
 defs=defs.replace(frm,to,1)
g={'__file__':str(old)}
with redirect_stdout(StringIO()):
 exec(compile(defs,str(old),'exec'),g)

tt,rr=(g[k] for k in ('t0','r0'))
# The pinned definitions bind t0,r0 to the exact bivariate generators,
# since the numerical fixture block has not executed.
l=g['d']-g['a']*g['zeta']
c=g['a']*g['r']*(g['gamma']/4-2*g['zeta'])
cl=lambda t:-3168*t**4+2640*t**3-720*t*t+72*t-2
cc=lambda t:4224*t**4-3168*t**3+720*t*t-48*t
Q4=[1,-24,180,-528,528]
poly=lambda f:sum(a*tt**i for i,a in enumerate(f))
assert c.n==cl(tt)*rr+cc(tt)
assert l.n.resultant(c.n,'r')==-32*poly(Q4)**2*poly(F13)
s=symbols('t')
theta=CRootOf(sum(c*s**i for i,c in enumerate(F13)),0)
K=QQ.algebraic_field(theta);t=K.from_sympy(theta)
assert K.mod.degree()==13 and cl(t)!=0
r=-cc(t)/cl(t)
assert t!=0 and r!=0 and r!=2
truep=exact_projection(K,t,r)
print('zero secant leader: one degree-13 scale field and a uniquely recovered actual leftover root')
print('all original tenth repeats and singular square solutions excluded; exact saturated late-product equation is irreducible quartic')

p,t0,r0,pi0=31,23,11,22
C=fmpz_mod_poly_ctx(p)
ms=C(F13)
assert ms.degree()==13 and ms(t0)==0 and ms.derivative()(t0)!=0
assert cl(t0)%p!=0 and (-cc(t0)*pow(cl(t0)%p,-1,p))%p==r0
def at(a):
 v=0
 for k in a.to_list():
  v=(v*t0+int(k.numerator)*pow(int(k.denominator)%p,-1,p))%p
 return v
mp=C([at(truep.get((0,i),K.zero))for i in range(5)])
assert mp==C([30,30,16,13,1]) and mp(pi0)==0 and mp.derivative()(pi0)!=0
ans=g['test']('l0',p,t0,r0,pi0)
assert len(ans[2])==16 and all(rec[0]=='23' for rec in ans[2])
print('simple place (31,23,11,22): actual tenth residue 23 and all 16 twelfth common gcds constant')
print('complete zero secant leader exclusion in the distinct/distinct r not 2 chart only')
