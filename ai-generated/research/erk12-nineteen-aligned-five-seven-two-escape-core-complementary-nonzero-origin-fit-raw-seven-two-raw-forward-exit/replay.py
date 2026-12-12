#!/usr/bin/env python3
# Real ERK12 radial marker, raw seventh and both following rows raw.
import sympy as s
x,r,sx,e,h,v=s.symbols("x r s e h v")
T=3*x*x-15*x+20; q=x*x-e*x+h;q2=q.subs(x,2); f=x*x*(2-x)
g=[(x*x-v)/2,(x**3-v)/3,(x**4+(x-2)*v)/4,(1-x)*v,(x**5+v*(x*x+x-3))/5]
wh=x*x*(x-1)*(3*x-7)/3
W=(-x**3*T+(14-3*x*x-3*x)*v)/12
G0=x*(x-1)*(x-2)*q
def fit(ff,gamma):
 p=s.Poly(s.rem(ff-gamma*f,G0,x),x); c=5*p.nth(4)/4
 pw=s.Poly(p.as_expr()-(x-2)*c*f/5,x)
 return [pw.nth(1),pw.nth(2),pw.nth(3),gamma-c/5,c]
vv=f-4*(x-1)*q/q2
V0=[-1,3,0]; fs=[(x**5,0),(x*x*f,4),(wh,-s.Rational(1,3))]

D=(4*e-2*h-4)*x*x+(-22*e+9*h+40)*x+2*h
assert s.cancel((vv+x*T)/(x-2)+D/q2)==0
out=[]
for j,(ff,gamma) in enumerate(fs[:2]):
 ls=fit(ff,gamma)
 I=s.expand(sum(w*z for w,z in zip(ls,g)))
 src=x**6/6 if j==0 else 0
 Ch=s.expand((I-src-V0[j]*W).subs(v,f))
 assert s.rem(Ch,x**2,x)==0
 B0=s.Poly(s.rem(s.cancel(Ch/x**2),(x-1)*q,x),x)
 Ph=s.rem(s.cancel(B0.as_expr()*((x-1)*q-q2)/(x-2)),(x-1)*q,x)/q2
 assert s.cancel(s.rem(Ph*(2-x)-B0.as_expr(),(x-1)*q,x))==0
 C2=s.simplify((I-src-V0[j]*W).subs({x:2,v:-4}))
 P0=s.expand(Ph+(-C2/4-Ph.subs(x,2))*(x-1)*q/q2)
 K=-(vv-f)*(vv+x*T)/12
 DF=(I-src-V0[j]*W).subs(v,vv)-vv*P0
 out.append(s.cancel(DF/K))
N0=2*x*(x-2);N1=(e-2)*x-h
assert s.cancel(out[0]+out[1]+q2*N0/D)==0 and s.cancel(out[1]+3*q2*N1/D)==0
basis=s.Matrix([[s.Poly(v,x).nth(i)for i in range(3)]for v in (D,N0,N1)])
assert s.expand(basis.det()-2*h*(12*e-5*h-28))==0

from flint import fmpq_mpoly_ctx,fmpq
C=fmpq_mpoly_ctx.get(('t','z','p'));t,z,p=C.gens();o=C.constant(0);one=C.constant(1)
def divexact(a,b):
 q,r=divmod(a,b);assert r==0;return q
D0=[-1,20,-120,300,-330,132]
D=lambda x:sum((a*x**i for i,a in enumerate(D0)),o)
B=[q*t**j for j,q in enumerate(D0)]
D2=D(2*t)
for i,k in ((3,20),(4,-15),(5,3)):B[i]-=D2*k/16
Cs=[o]*5;Cs[-1]=B[5]
for i in (3,2,1,0):Cs[i]=B[i+1]+2*Cs[i+1]
assert B[0]+2*Cs[0]==0
a4=Cs[4]
Q=z*o
for j,a in enumerate(Cs):Q+=a*z**j
rp=[o]*4;rp[3]=Cs[4]
for i in (2,1,0):rp[i]=Cs[i+1]+z*rp[i+1]
assert Cs[0]+z*rp[0]==Q
U=sum(((2**j+4)*a for j,a in enumerate(rp)),o)
V=sum(((2**j+4)*a for j,a in enumerate(Cs[:4])),o)
assert a4.gcd(V)==one
J=U.resultant(Q,'z')

H=divexact(J,a4**4)
assert J.degrees()==(35,0,0) and H.degrees()==(15,0,0)
from flint import fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx

assert Q.degrees()==(5,4,0) and U.degrees()==(5,3,0)
print('Exact cubic degree-drop exclusion and quartic ratio projection degree 35, guarded degree 15.',flush=True)

prime=1609
assert all(prime%q!=0 for q in range(2,41))
U0=fmpz_mod_poly_ctx(prime)
def mr(a):
 return int(a.numerator)*pow(int(a.denominator),-1,prime)%prime
d=H.to_dict()
h=U0([mr(d.get((i,0,0),fmpq(0))) for i in range(16)])
assert h.degree()==15 and h.gcd(h.derivative()).degree()==0 and h(0)!=0
factors=h.factor()[1]
assert sorted(f.degree() for f,_ in factors)==[1,1,13]
for f,m in factors:
 assert m==1
 F=fq_default_ctx(modulus=f,var='u',check_modulus=False)
 Z=fq_default_poly_ctx(F)
 tt=F.gen()
 assert tt!=0 and Z([F(int(a)) for a in f.coeffs()])(tt)==0
 def at(q,j,zz=None):
  ans=[F(0) for _ in range(q.degrees()[j]+1)]
  tp=[tt**i for i in range(q.degrees()[0]+1)]
  zp=None if zz is None else [zz**i for i in range(q.degrees()[1]+1)]
  for a,b in q.to_dict().items():
   ans[a[j]]+=F(mr(b))*tp[a[0]]*(F(1) if zp is None else zp[a[1]])
  return Z(ans)
 q0,u0=at(Q,1),at(U,1)
 assert q0.degree()==4 and u0.degree()==3
 g=q0.gcd(u0)
 assert g.degree()==1
 zz=-g[0]/g[1]
 x=Z.gen()
 qz=Z([at(v,2,zz)[0]for v in rp])
 q1=qz(1)
 f0=x*x*(2-x)
 n,rem=divmod(qz-q1*f0,x-1)
 assert rem==0 and n.degree()==2 and q1!=0
 sc=n.leading_coefficient()
 q0=n/sc
 e,h=-q0[1],q0[0]
 tt0=12*e-5*h-28
 assert h!=0 and q0(2)!=0 and tt0!=0
print('All 15 scale slots: unit harmonic reconstruction and nonzero slope separation determinant.',flush=True)
