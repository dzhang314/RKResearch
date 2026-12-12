#!/usr/bin/env python3
# Genuinely coupled zero terminal marker at the first-five P-root.
from itertools import combinations,permutations
from flint import fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
prime=1697;U=fmpz_mod_poly_ctx(prime)
D=U([-1,20,-120,300,-330,132]);X0=U.gen()
roots=sorted(D.roots(),key=lambda w:int(w[0]));assert [int(a)for a,m in roots]==[216,337,849,1361,1482] and all(m==1 for _,m in roots) and 132%prime!=0
from math import prod
fixed=[int(a)for a,m in roots]
checks=[(prod(a-z for z in rr)+4*prod(a*pow(2,-1,prime)%prime-z for z in rr))%prime
        for rr in combinations([0]+fixed,3)for a in fixed if a not in rr]
assert len(checks)==50 and prod(checks)%prime==277
def reduced_harmonic(a):
 t=a/2; A=D.derivative()(a); B=-8*D(t)/a
 assert A+B!=0 and t not in [w for w,m in roots]+[U(0)]
 xi=(A*t+B*a)/(A+B)
 assert xi not in (0,t,a,1) and D(xi)!=0
 qt=(D//(X0-a)).compose(t*X0)
 num=(t-xi)*qt
 den=qt(1)*(t*X0-xi)
 assert den(1)!=0 and num(2)==-4*den(2)
 pol=num-X0*X0*(2-X0)*den
 assert pol.degree()==4 and pol.gcd(pol.derivative()).degree()==0 and pol(1)==0
 return xi,qt,num,den,(pol//(X0-1)).monic()
def lift(F,Z,u):return Z([F(int(c))for c in u.coeffs()])
def det(A,z):
 if len(A)==1:return A[0][0]
 return sum(((-1)**i*v*det([r[:i]+r[i+1:]for r in A[1:]],z)for i,v in enumerate(A[0])),z)
def fit(a,S,R,F,Z,num,den,ph):
 X=Z.gen();zz=Z(0);q=lambda n,m:F(n)/m
 hm=lambda x:x*x*(2-x)
 wh=lambda x:x*x*(x-1)*(3*x-7)/3
 W0=lambda x,v:(-x**3*(3*x*x-15*x+20)+(14-3*x*x-3*x)*v)/12
 donors=[(F(1),F(1)),(F(2),F(-4)),(F(2),F(0)),(S,hm(S)),(R,hm(R))]
 B=lambda x,v:[x,x*x,x**3,v,x**4+q(1,5)*(x-1)*v]
 g=lambda x,v:[(x*x-v)/2,(x**3-v)/3,(x**4+(x-2)*v)/4,(1-x)*v,(x**5+v*(x*x+x-3))/5]
 cols=[B(u,v)for u,v in donors]
 M=[[q[i]for q in cols]+[F(i==j)for j in range(5)]for i in range(5)]
 for i in range(5):
  j=next(j for j in range(i,5)if M[j][i]!=0);M[i],M[j]=M[j],M[i]
  M[i]=[v/M[i][i]for v in M[i]]
  for j in range(5):
   if j!=i:M[j]=[a-M[j][i]*b for a,b in zip(M[j],M[i])]
 I=[r[5:]for r in M]
 dot=lambda a,b:sum((u*v for u,v in zip(a,b)),zz)
 row=lambda ff:[sum((ff(u,v)*I[i][j]for i,(u,v)in enumerate(donors)),F(0))for j in range(5)]
 targets=[lambda x,v:x**5,lambda x,v:x*x*v,W0]
 co=[row(ff)for ff in targets];drv=row(lambda x,v:(x-1)*v)
 assert dot(drv,g(X,Z(0)))==W0(X,Z(0))
 anchors=[F(1),F(2),S,R]
 def lag(vals):
  out=zz
  for u,v in zip(anchors,vals):
   z=Z(v)
   for w in anchors:
    if u!=w:z=z*(X-w)/(u-w)
   out+=z
  return out
 Nv=lift(F,Z,num);Dv=lift(F,Z,den)
 def nrow(func):
  c=func(X,Z(0));C=func(X,Z(1))-c
  return c*Dv+C*Nv
 G3=lag([(u-2)*W0(u,v)/v for u,v in zip(anchors,[F(1),F(-4),hm(S),hm(R)])])
 gcut=(X-1)*(X-2)*(X-S)*(X-R)
 KK,rem=divmod((X-2)*nrow(W0)-Nv*G3,gcut);assert rem==0
 TT=[]
 for j,c in enumerate(co):
  sf=lambda x:x**6/6 if j==0 else 0*x
  Vc=(-1,3,0)[j]
  PP0=lag([(dot(c,g(u,v))[0]-sf(u)-Vc*W0(u,v))/v for u,v in zip(anchors,[F(1),F(-4),hm(S),hm(R)])])
  p0=nrow(lambda x,v:dot(c,g(x,v))-sf(x)-Vc*W0(x,v))-Nv*PP0
  dd,rem=divmod(p0,gcut);assert rem==0
  TT.append(dd)
 assert q(3,2)*(TT[0]+TT[1])+TT[2]==KK
 common=KK
 for qx in TT:common=common.gcd(qx)
 M4=[[q[i]for i in range(4)]for q in [KK,TT[0],TT[1]]]
 k=[(-1)**i*det([u[:i]+u[i+1:]for u in M4],F(0))for i in range(4)]
 delta=k[1]**2-k[0]*k[2]
 q8=X*X if delta==0 else (X*X-(k[1]*k[2]-k[0]*k[3])/delta*X+(k[2]**2-k[1]*k[3])/delta)
 harm=lift(F,Z,ph)

 assert KK.degree()==3 and common.degree()==0 and delta!=0 and q8.gcd(harm*gcut*X*Dv).degree()==0
 Q2=(2-S)*(2-R)
 B0=X*X*(2-X)-4*(X-1)*(X-S)*(X-R)/Q2
 B1=(X-1)*(3*X-7)+(X-1)*(X-S)*(X-R)/Q2
 mm0=(Nv*(Nv-Dv*B0))%q8
 mm1=(Dv*(Nv*B1+3*(X-2)*nrow(W0)))%q8
 flag=mm0[0]*mm1[1]-mm0[1]*mm1[0]
 yh=-(harm[2]+S+R)
 assert harm(yh)==0 and yh not in (0,1,2,S,R) and Dv(yh)!=0 and KK(yh)!=0
 ph0= Nv + X*(3*X*X-15*X+20)*Dv

 ls=[T(yh)/KK(yh)for T in TT]
 gcut2=gcut*(X-yh)
 vh=hm(yh)
 E=[]
 for j,(cf,ff,Ls) in enumerate(zip(co,targets,ls)):
  Lx=(-1,3,0)[j]+Ls*(X-2)
  E.append(ff(yh,vh)-dot(cf,B(yh,vh)))
 # The driver rebate is zero exactly for this harmonic donor, so the added coefficients are constant.
 assert (yh-1)*vh==dot(drv,B(yh,vh))[0]
 assert any(e!=0 for e in E)
 dd=[]
 for T,Lt in zip(TT,ls):
  f0,r0=divmod(T-Lt*KK,X-yh);assert r0==0
  dd.append(f0)
 assert flag!=0
 core,rr=divmod(ph0,X-2)
 assert ph0.degree()==4 and core.degree()==3 and rr==0
 gh=core
 for i,j in combinations(range(3),2):gh=gh.gcd(dd[i]*E[j]-dd[j]*E[i])
 assert gh.degree()==0
 return True

checks=[]
for aa,m in roots:
 a=int(aa)
 xi,qt,num,den,ph=reduced_harmonic(aa)
 pprod=1
 from math import lcm
 for ff,m in ph.factor()[1]:
  assert m==1
  pprod=lcm(pprod,ff.degree())
 F=fq_default_ctx(prime,pprod,var='z')
 Z=fq_default_poly_ctx(F)
 rr=lift(F,Z,ph).roots()
 assert len(rr)==3 and all(m==1 for _,m in rr)
 for (S,_),(R,_) in permutations(rr,2):
  assert S not in (0,1,2) and R not in (0,1,2,S)
  assert fit(a,S,R,F,Z,num,den,ph)
  checks.append(a)

assert len(checks)==30 and all(checks.count(a)==6 for a in fixed)
print('Fixed-divisor gates: 50 cubic assignments and all five quadratic-multiplier scales excluded.',flush=True)
print('The rational profile gives 30 ordered early harmonic slots at 1697; all genuine calibrations retain their guards.',flush=True)
print('Both eighth-stage alternatives excluded: original nonharmonic square determinant and harmonic ninth constant gcd.',flush=True)
