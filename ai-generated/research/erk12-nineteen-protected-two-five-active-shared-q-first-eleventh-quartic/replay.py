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
assert s.cancel(A0.subs(X,r))==s.cancel(J0.subs(X,r))==0
An=s.Poly(s.fraction(s.factor(A.as_expr()))[0],X,z,r).primitive()[1].as_expr()
Zn=s.Poly(s.fraction(s.factor(Z0.as_expr()))[0],X,z,r).primitive()[1].as_expr()
assert s.Poly(An,z,r,X).degree_list()==s.Poly(Zn,z,r,X).degree_list()==(8,4,2)

import flint
from collections import defaultdict
from functools import reduce
from math import lcm
kk,U=s.symbols('k u')
d5=lambda v:132*v**5-330*v**4+300*v**3-120*v*v+20*v-1
J4=66*kk**4-132*kk**3+84*kk**2-18*kk+1
D4=s.cancel((d5(U)-d5(kk))/(U-kk))
H4=s.Poly(s.cancel(X**4*D4.subs(U,kk*U/X)),U,X,kk).as_expr()
Q4=s.Poly(s.cancel((8*H4.subs(U,z)-z**2*P*H4.subs(U,2))/(z-2)),X,z,kk).primitive()[1].as_expr()
Jr=s.integrate((X-r)*(X-1)*K,(X,0,r))
Qr=s.Poly(s.fraction(s.factor(2*r*D(r)*H4.subs(U,r)-3*Jr*H4.subs(U,2)))[0],z,r,X,kk).primitive()[1].as_expr()
c=flint.fmpz_mpoly_ctx.get(("z","r","x","k"),"lex")
f=lambda v:c.from_dict({m:int(k) for m,k in s.Poly(v,z,r,X,kk,domain=s.ZZ).terms()})
qp=flint.fmpq_poly([1,-18,84,-132,66])
def rem4(v):
 groups=defaultdict(lambda:[0]*(int(v.degrees()[3])+1))
 for m,b in v.to_dict().items():
  groups[tuple(map(int,m[:3]))][int(m[3])]=int(b)
 terms={}
 dl=1
 for m,p in groups.items():
  hh=flint.fmpq_poly(p)%qp
  for i,a in enumerate(hh.coeffs()):
   if a:
    terms[m+(i,)]=a
    dl=lcm(dl,int(a.denom()))
 return c.from_dict({m:int(a*dl) for m,a in terms.items()})
aa,bb=f(An),f(Zn)
S0=aa.resultant(bb,"x")
assert S0.degrees()==(32,16,0,0)
sheets={int(g.degrees()[1]):g for g,m in S0.factor()[1] if g.degrees()[1]>=3}
assert set(sheets)=={3,12}
prod=f(z*r)*sheets[3]*sheets[12]
assert S0.gcd(prod).degrees()==S0.degrees()==prod.degrees()
qq,rr=f(Q4),f(Qr)
assert qq.degrees()==(3,0,4,4) and rr.degrees()==(3,6,4,4)
probes=[]
for a,b in [(aa,qq),(bb,qq),(aa,rr)]:
 zz=rem4(a.resultant(b,"x"))
 assert zz.degrees() in [(38,16,0,3),(38,28,0,3)]
 probes.append(zz)

Z3=9*z**3-39*z*z+50*z-12
ab=aa.resultant(bb,"r")
assert ab.degrees()==(58,0,16,0)
base=next(g for g,m in ab.factor()[1] if g.degrees()==(19,0,12,0))
prod=f(z**8*(z-2)**8*X**4*(3*z-5)**2*(z-3)**4*P**3
       *(9*z*z-46*z+60)**4*Z3)*base
assert ab.gcd(prod).degrees()==ab.degrees()==prod.degrees()
nf=rem4(qq).resultant(f(J4),"k")
assert nf.degrees()==(12,0,16,0)
F0=base.resultant(nf,"x")
fac0=F0.factor()[1]
assert F0.degrees()==(448,0,0,0)
assert sorted((d.degrees(),m) for d,m in fac0)==[((1,0,0,0),32),((416,0,0,0),1)]
big=next(d for d,m in fac0 if d.degrees()[0]==416)
assert F0.gcd(f(z**32)*big).degrees()==F0.degrees()
c0=[0]*417
for (i,j,k,l),v in big.to_dict().items():
 assert not (j or k or l)
 c0[int(i)]=int(v)

pr=13
Fp=flint.nmod_poly(c0,pr)
assert Fp.degree()==416
fac=Fp.factor()[1]
expect=[2,2,2,4,6,10,26,40,46,52,104,122]
assert sorted(int(q.degree()) for q,_ in fac)==expect and all(m==1 for q,m in fac)
seen=[]
for q,_ in fac:
 KC=flint.fq_default_ctx(
     modulus=flint.fmpz_mod_poly_ctx(pr)(list(map(int,q.coeffs()))),
     var="z",fq_type="FQ_NMOD",check_modulus=False)
 P0=flint.fq_default_poly_ctx(KC)
 Z=KC.gen(); zero=KC.zero(); one=KC.one()
 cv=lambda a:KC(int(a)%pr)
 def powv(x,m):
  out=[one]
  for i in range(m):out.append(out[-1]*x)
  return out
 def obs(v,j,xc=zero,rc=zero):
  n=tuple(map(int,v.degrees()))
  zp=powv(Z,n[0]); xp=powv(xc,n[2]); rp=powv(rc,n[1])
  co=[zero]*(n[j]+1)
  for m,a in v.to_dict().items():
   i,r0,k,e=map(int,m); d=cv(a)*zp[i]
   if j!=1:d*=rp[r0]
   if j!=2:d*=xp[k]
   co[int(m[j])]+=d
  return P0(co)
 a,b=obs(base,2),obs(nf,2)
 assert a.degree()==12 or b.degree()==16
 g=a.gcd(b)
 assert g.degree()==1
 X0=-g[0]/g[1]
 a,b=obs(aa,1,xc=X0),obs(bb,1,xc=X0)
 assert a.degree()==4 or b.degree()==4
 g=a.gcd(b)
 assert g.degree()==1
 R0=-g[0]/g[1]
 J=obs(f(J4),3,xc=X0,rc=R0)
 assert J.degree()==4
 assert J.gcd(obs(qq,3,xc=X0,rc=R0)).gcd(obs(rr,3,xc=X0,rc=R0)).degree()==0
 seen.append(int(q.degree()))
assert sorted(seen)==expect
print("nonmidpoint shared 10/11 degree416 original markers excluded in all mod-13 fields",expect,flush=True)

def remz(v,h):
 qp=flint.fmpq_poly(list(map(int,reversed(s.Poly(h,z).all_coeffs()))))
 groups=defaultdict(lambda:[0]*(int(v.degrees()[0])+1))
 for m,b in v.to_dict().items():
  groups[tuple(map(int,m[1:]))][int(m[0])]=int(b)
 terms={}
 dl=1
 for m,p in groups.items():
  hh=flint.fmpq_poly(p)%qp
  for i,a in enumerate(hh.coeffs()):
   if a:
    terms[(i,)+m]=a
    dl=lcm(dl,int(a.denom()))
 return c.from_dict({m:int(a*dl) for m,a in terms.items()})

grd=f(s.factor(r*(r-1)*(r-2)*(r-z)*Q.subs(X,r)*s.fraction(s.factor(D(r)))[0]))
assert s.discriminant(P,z)<0 and s.discriminant(9*z*z-46*z+60,z)<0
for Zpol,expected in ((3*z-5,(1,3)),(Z3,(1,3)),(z-3,(2,6))):
 pp=s.Poly(Zpol,z,domain=s.QQ)
 if pp.degree()==1:
  K0=s.QQ;zz=-pp.rep.to_list()[1]/pp.rep.to_list()[0]
 else:
  assert pp.is_irreducible
  K0=s.QQ.algebraic_field(s.CRootOf(pp,0));zz=K0.unit
 def obs_small(v):
  a=[K0.zero]*(int(v.degrees()[1])+1)
  zs=[zz**j for j in range(int(v.degrees()[0])+1)]
  for (i,j,xv,kv),q in v.to_dict().items():
   assert not xv and not kv
   a[int(j)]+=K0.convert(int(q))*zs[int(i)]
  return s.Poly.from_list(list(reversed(a)),r,domain=K0)
 G0=obs_small(grd)
 Ns=[obs_small(remz(M,Zpol).resultant(f(J4),"k")) for M in probes]
 for d,e in zip((3,12),expected):
  g=obs_small(sheets[d])
  for M in Ns:g=g.gcd(M)
  gd=g.gcd(G0.rem(g)**max(1,g.degree()))
  assert g.degree()==gd.degree()==e
 print("nonmidpoint small exact complete fibre",Zpol,expected,flush=True)
print("all nonmidpoint fixed 10/11 clean pairs excluded")
