#!/usr/bin/env python3
# One nonfixed additional factor, b absent at original stages six/seven.
from sympy import QQ, GF, Poly, CRootOf, symbols, sqrt
from sympy.polys.rings import ring

def exact(K,a,b):
 C,r=ring('d',K); X,x0=ring('x',K)
 t=a/2; B=b/t
 D5=132*x0**5-330*x0**4+300*x0**3-120*x0*x0+20*x0-1
 raw=(x0*D5).exquo((x0-a)*(x0-b))
 N=sum((c*t**i[0]*x0**i[0]for i,c in raw.items()),X.zero)
 N=N/N.evaluate(x0,K.one)
 H=(N-x0*x0*(2-x0)).exquo(x0*(x0-1))
 A,H1,J0=H[(2,)],H[(1,)],H[(0,)]
 Gamma=4-20*A-8*H1-3*J0
 ell=-(H1+2*A)*B-J0
 assert ell!=K.zero
 xx=J0*(B-2)/ell
 J=A+r;e=2*r-H1;j=C(J0);Q2=4*J-2*e+j;U=7*e-3*j-16*J
 assert Gamma!=K.zero and N.evaluate(x0,xx)!=K.zero
 def D(x):return 1+r*(x-1)
 def f(x):return x*x*(2-x)
 vbden=2*D(B)+Gamma*(B-xx)/(2*(xx-2))
 vbnum=f(B)*vbden+2*B*(B-1)*(J*B*B-e*B+j)
 def sq(x,P,T):
  Rr=U*f(x)+2*x*(x-1)*((x-2)*J-U)
  Qr=6*Q2*x
  W=(-x**3*(3*x*x-15*x+20)*T+(14-3*x*x-3*x)*P)/12
  return U*P*P-Rr*P*T-Qr*W*T
 u=N.evaluate(x0,xx)
 P=sq(xx,C(u),D(xx));Q=sq(B,vbnum,vbden)
 W=(-xx**3*(3*xx*xx-15*xx+20)*D(xx)+(14-3*xx*xx-3*xx)*u)/12
 K8=(xx-2)*W*Q2+u*(xx-1)*((3*xx-7)*Q2+(J*xx*xx-e*xx+j))/3
 G=P.gcd(Q)
 assert P.degree()==Q.degree()==2 and G.degree()==K8.degree()==1 and K8.exquo(G).degree()==0
 qb=J*B*B-e*B+j
 gamma=(5*e*B*B-4*e*B-6*j*B+6*j-4*J*B**3+2*J*B*B)/(4*B)
 same_num=f(B)*gamma-B*(B-2)*(B-1)*qb
 PP=sq(B,same_num,gamma)
 pp=PP.exquo(qb)
 assert PP.degree()==2 and qb.degree()==pp.degree()==1
 return pp

from flint import fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
from itertools import permutations,combinations
from collections import Counter
p=1697; C=fmpz_mod_poly_ctx(p); r=C.gen();D5=C([-1,20,-120,300,-330,132]);roots=sorted((x for x,m in D5.roots()),key=int)
def det(A,z):
 if len(A)==1:return A[0][0]
 return sum(((-1)**i*v*det([r[:i]+r[i+1:]for r in A[1:]],z)for i,v in enumerate(A[0])),z)
def same_gate(F,Z,N,D,e,j,S,R,b,Vb,RR,q):
 X=Z.gen();zero=Z(0);f=lambda x:x*x*(2-x)
 W0=lambda x,v:(-x**3*(3*x*x-15*x+20)+(14-3*x*x-3*x)*v)/12
 B=lambda x,v:[x,x*x,x**3,v,x**4+(x-1)*v/5]
 gg=lambda x,v:[(x*x-v)/2,(x**3-v)/3,(x**4+(x-2)*v)/4,(1-x)*v,(x**5+v*(x*x+x-3))/5]
 donors=[(F(1),F(1)),(F(2),F(-4)),(F(2),F(0)),(S,f(S)),(R,f(R))]
 cols=[B(a,v)for a,v in donors]
 M=[[c[i]for c in cols]+[F(i==j)for j in range(5)]for i in range(5)]
 for i in range(5):
  cand=[k for k in range(i,5) if M[k][i]!=0]
  if not cand:return ('singular old',)
  k=cand[0];M[i],M[k]=M[k],M[i]
  M[i]=[v/M[i][i]for v in M[i]]
  for k in range(5):
   if k!=i:M[k]=[a-M[k][i]*b for a,b in zip(M[k],M[i])]
 Mi=[r[5:]for r in M]
 dot=lambda a,b:sum((u*v for u,v in zip(a,b)),zero)
 row=lambda ff:[sum((ff(a,v)*Mi[i][j]for i,(a,v) in enumerate(donors)),F(0))for j in range(5)]
 targets=[lambda x,v:x**5,lambda x,v:x*x*v,W0]
 scalar=[lambda x:x**6/6,lambda x:0*x,lambda x:0*x]
 co=[row(ff)for ff in targets];drv=row(lambda x,v:(x-1)*v)
 def ddrv(x,v):
  d=(x-1)*v-dot(drv,B(x,v))[0]
  assert d==F(5)*(x-2)*(v-f(x))/4
  return d
 def ap(h):
  c=h(X,Z(0));v=h(X,Z(1))-c
  return D*c+N*v
 anchors=[F(1),F(2),S,R];Vas=[F(1),F(-4),f(S),f(R)]
 def lag(Y):
  out=zero
  for a,v in zip(anchors,Y):
   oo=Z(v)
   for c in anchors:
    if c!=a:oo=oo*(X-c)/(a-c)
   out=out+oo
  return out
 G3=lag([(a-2)*W0(a,v)/v for a,v in zip(anchors,Vas)])
 K=(b-2)*W0(b,Vb)-Vb*G3(b)
 if K==0:return ('K8',)
 base=[];coeffb=[];der=[];slopes=[]
 Dv=ddrv(b,Vb)
 for i,(ff,sf,cf,L0) in enumerate(zip(targets,scalar,co,[-1,3,0])):
  P0=lag([(dot(cf,gg(a,v))[0]-sf(a)-L0*W0(a,v))/v for a,v in zip(anchors,Vas)])
  slope=(dot(cf,gg(b,Vb))[0]-sf(b)-L0*W0(b,Vb)-Vb*P0(b))/K
  slopes.append(slope)
  def f0(x,v,H,G):
   return dot(cf,gg(x,v))-sf(x)-L0*W0(x,v)-v*H-slope*((x-2)*W0(x,v)-v*G)
  base.append(ap(lambda x,v:f0(x,v,P0,G3))*q*D)
  der.append(f0(b,F(1),P0(b),G3(b))-f0(b,F(0),P0(b),G3(b)))
  coeffb.append((ff(b,Vb)-dot(cf,B(b,Vb))[0]-L0*Dv))
 atb=[x-ls*(b-2)*Dv for x,ls in zip(coeffb,slopes)]
 Aplus=der[0]+der[1];Cplus=atb[0]+atb[1]
 if Cplus==0:
  return ('b9 derivative only',Aplus!=0)
 tau0=-Aplus/Cplus
 assert all(i+j*tau0==0 for i,j in zip(der,atb))
 wv=W0(b,F(1))-W0(b,F(0))
 V9=RR(b)+q(b)*(wv+tau0*Dv)-Vb
 if V9==Vb:return ('v9 coincide',)
 tau=tau0*(V9-Vb);W9=W0(b,V9)+tau*Dv
 assert V9*V9-V9*RR(b)==q(b)*W9
 d9=ddrv(b,V9)
 more=[]
 for i,(ff,cf,L0,ls) in enumerate(zip(targets,co,[-1,3,0],slopes)):
  w9=W9 if i==2 else ff(b,V9)
  more.append([coeffb[i]-ls*(X-2)*Dv,w9-dot(cf,B(b,V9))[0]-(L0+ls*(X-2))*d9])
 rank2=lambda A:any(a[i]*b[j]-a[j]*b[i]!=0 for a,b in combinations(A,2)for i,j in combinations(range(len(a)),2))
 if not rank2([[v(2)for v in row]for row in more]):return ('rank2 at a loss',)
 if not rank2([[der[i]]+[v(b)for v in more[i]]for i in range(3)]):return ('rank2 at b loss',)
 base.append(q*D*ap(W0)-N*(N-D*RR));more.append([Z(Dv),Z(d9)])
 mat=[[d]+ss for d,ss in zip(base,more)]
 old=X*X*(X-1)*(X-S)*(X-R)
 polys=[]
 for row in combinations(mat,3):
  a,r=divmod(det(row,zero),old);assert r==0;polys.append(a)
 cg=polys[0]
 for ff in polys[1:]:cg=cg.gcd(ff)
 return ('ok',tuple(g.degree() for g in polys),cg.degree())

def mods(a,b,exactp):
 a,b=roots[rootsint.index(a)],roots[rootsint.index(b)]
 t=a/2;B=b/t
 raw=((r*D5)//((r-a)*(r-b))).compose(t*r)
 N=raw/raw(1)
 H=(N-r*r*(2-r))//(r*(r-1))
 A,H1,J0=H[2],H[1],H[0]
 J=A+r; e=2*r-H1; j=C(J0);Q2=4*J-2*e+j;U=7*e-3*j-16*J
 def D(x):return 1+r*(x-1)
 def f(x):return x*x*(2-x)
 qb=J*B*B-e*B+j
 gamma=(5*e*B*B-4*e*B-6*j*B+6*j-4*J*B**3+2*J*B*B)/(4*B)
 vbden=gamma
 vbnum=f(B)*gamma-B*(B-2)*(B-1)*qb
 W=(-B**3*(3*B*B-15*B+20)*vbden+(14-3*B*B-3*B)*vbnum)/12
 P=U*vbnum*vbnum-(U*f(B)+2*B*(B-1)*((B-2)*J-U))*vbnum*vbden-6*Q2*B*W*vbden
 K=(B-2)*W*Q2+vbnum*(B-1)*((3*B-7)*Q2+qb)/3
 PP,rr=divmod(P,qb);assert rr==0 and PP.degree()==1 and exactp.degree()==1
 assert PP.monic()==exactp.monic()
 d=PP.roots()[0][0]
 assert d!=0 and U(d)!=0 and J(d)!=0 and vbden(d)!=0 and qb(d)!=0 and D(B)(d)!=0 and D(0)(d)!=0 and D(2)(d)!=0 and K(d)!=0
 HH=H-d*r*(2-r); assert HH.degree()==2 and HH.gcd(HH.derivative()).degree()==0
 F=fq_default_ctx(p,2,var='z');Z=fq_default_poly_ctx(F); yy=Z.gen()
 cv=lambda a:F(int(a))
 lift=lambda P:Z([cv(v)for v in P.coeffs()])
 old=lift(HH).roots();assert len(old)==2 and all(m==1 for _,m in old)
 (S,_),(R,_)=old
 assert S not in (F(0),F(1),F(2),cv(B),R) and R not in (F(0),F(1),F(2),cv(B))
 assert lift(1+d*(r-1))(S)!=0 and lift(1+d*(r-1))(R)!=0
 e0=cv(e(d)/J(d));j0=cv(j(d)/J(d));u0=cv(U(d)/J(d))
 r3=yy*yy*(2-yy)+2*yy*(yy-1)*(yy-2-u0)/u0
 qx=6*(4-2*e0+j0)*yy/u0
 assert same_gate(F,Z,lift(N),lift(1+d*(r-1)),e0,j0,S,R,cv(B),cv(vbnum(d)/vbden(d)),r3,qx)==('ok',(5,4,4,4),0)

rootsint=list(map(int,roots));assert rootsint==[216,337,849,1361,1482]
def cv(n):return int(n.numerator)*pow(int(n.denominator)%p,-1,p)%p
def phi(n,x):
 o=0
 for a in n.to_list():o=(o*x+cv(a))%p
 return o
X=symbols('X'); g=Poly(33*X**4-30*X**2+5,X);assert g.is_irreducible
K4=QQ.algebraic_field(CRootOf(g.as_expr(),2));A4=(1+K4.unit)/2
aa=sqrt((15-2*sqrt(15))/33);bb=sqrt((15+2*sqrt(15))/33)
K8=QQ.algebraic_field(aa+2*bb);assert K8.mod.degree()==8
A8=(1+K8.from_sympy(aa))/2;B8=(1+K8.from_sympy(bb))/2
mid=pow(2,-1,p); rest=[a for a in rootsint if a!=mid]
cases=[('midpoint first',K4,K4(1)/2,A4,[(mid,b,2*b-1)for b in rest]),
 ('midpoint second',K4,A4,K4(1)/2,[(a,mid,2*a-1)for a in rest]),
 ('reflected',K4,A4,1-A4,[(a,(1-a)%p,2*a-1)for a in rest]),
 ('cross',K8,A8,B8,[(a,b,2*a-1+2*(2*b-1))for a,b in permutations(rest,2)if (a+b)%p!=1])]
for label,Ka,a,b,ls in cases:
 P=exact(Ka,a,b)
 for ar,br,t0 in ls:
  s=0
  for c in Ka.mod.to_list():s=(s*t0+cv(c))%p
  assert s==0 and phi(a,t0)==ar and phi(b,t0)==br
  el=C([phi(P.get((i,),Ka.zero),t0)for i in (0,1)])
  mods(ar,br,el)
 print(f'{label}: {len(ls)} exact mixed exits and paired eighth/ninth original tenth exclusions.',flush=True)
