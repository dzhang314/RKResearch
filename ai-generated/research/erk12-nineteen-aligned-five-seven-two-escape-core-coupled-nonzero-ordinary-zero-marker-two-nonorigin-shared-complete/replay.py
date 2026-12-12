#!/usr/bin/env python3
# Two nonorigin shared roots and one additional nonfixed root, literal paired six/seven.
from sympy import QQ, GF, Poly, CRootOf, symbols, sqrt
from sympy.polys.rings import ring
from itertools import combinations
def exact(K,a,b):
 M,y,d=ring('y,d',K);L,x=ring('y',K);T,w=ring('d',K)
 rat=lambda n,d=1:K(n)/K(d)
 def ff(x):return x*x*(2-x)
 def wh(x):return x*x*(x-1)*(3*x-7)*rat(1,3)
 def B(x,v):return [x,x*x,x**3,v,x**4+(x-1)*v*rat(1,5)]
 def g(x,v):return [(x*x-v)*rat(1,2),(x**3-v)*rat(1,3),(x**4+(x-2)*v)*rat(1,4),(1-x)*v,(x**5+v*(x*x+x-3))*rat(1,5)]
 def dot(a,b):return sum((x*y for x,y in zip(a,b)),M.zero)
 t=a/2;S=b/t
 d5=132*x**5-330*x**4+300*x**3-120*x*x+20*x-1
 raw=(x*d5).exquo((x-a)*(x-b))
 n=sum((c*t**i[0]*x**i[0]for i,c in raw.items()),L.zero)
 n=n/n.evaluate(x,K.one)
 N=sum((c*y**i[0]for i,c in n.items()),M.zero)
 D=1+d*(y-1)
 ps=[(rat(1),rat(1)),(rat(2),rat(-4)),(rat(2),rat(0)),(S,ff(S)),(S,rat(0))]
 hh=[rat(0),rat(0),rat(-4,3),wh(S),-S**3*(3*S*S-15*S+20)*rat(1,12)]
 vals=[B(a,b)for a,b in ps]
 # Independent first-four calculation at the virtual seventh, before solving
 # the five-donor system. This evaluates the actual driver input, not W.
 gg=g(S,rat(0))
 old=[[vals[j][i]for j in range(4)]+[gg[i]]for i in range(4)]
 for i in range(4):
  q=next(j for j in range(i,4)if old[j][i]!=K.zero)
  old[i],old[q]=old[q],old[i]
  iv=K.one/old[i][i];old[i]=[v*iv for v in old[i]]
  for j in range(4):
   if j!=i:old[j]=[v-old[j][i]*w for v,w in zip(old[j],old[i])]
 assert sum(((u-1)*v*old[i][-1] for i,(u,v) in enumerate(ps[:4])),K.zero)==hh[-1]
 IM=[[u[i]for u in vals]+[rat(i==j)for j in range(5)]for i in range(5)]
 for i in range(5):
  j0=next(j for j in range(i,5)if IM[j][i]!=K.zero);IM[i],IM[j0]=IM[j0],IM[i]
  iv=K.one/IM[i][i];IM[i]=[a*iv for a in IM[i]]
  for j in range(5):
   if j!=i:IM[j]=[x-IM[j][i]*y for x,y in zip(IM[j],IM[i])]
 IM=[r[5:]for r in IM]
 get=lambda L:[sum((L[i]*IM[i][j]for i in range(5)),K.zero)for j in range(5)]
 df=get([(a-1)*b for a,b in ps])
 W0=lambda x,v:dot(df,g(x,v))
 ev=lambda P:P.get((0,0),K.zero)
 assert all(ev(W0(M(a),M(b)))==v for (a,b),v in zip(ps,hh))
 ds=y*(y-1)*(y-2)*(y-S);N0=N.exquo(y)
 subs=lambda F:F(y,M.zero)*D+(F(y,M.one)-F(y,M.zero))*N
 CS=[]
 for stage in range(3):
  target=[lambda x,v:x**5,lambda x,v:x*x*v,W0][stage]
  sf=[lambda x:x**6*rat(1,6),lambda x:x*0,lambda x:x*0][stage]
  oc=get([a**5 for a,b in ps] if stage==0 else [a*a*b for a,b in ps]if stage==1 else hh)
  I=lambda x,v:dot(oc,g(x,v))
  base=rat((-1,3,0)[stage])
  vv=(ev(I(M(S),M.zero))-sf(S))/hh[-1]
  slope=(vv-base)/(S-2)
  Lf=lambda X:base+slope*(X-2)
  anchors=(rat(1),rat(2),S);Va=(rat(1),rat(-4),ff(S))
  P=M.zero
  for a1,b1,W1 in zip(anchors,Va,[hh[0],hh[1],hh[3]]):
   value=(ev(I(M(a1),M(b1)))-sf(a1)-Lf(a1)*W1)/b1
   term=M(value)
   for c in anchors:
    if c!=a1:term=term*(y-c)/(a1-c)
   P+=term
  nF=subs(lambda x,v:I(x,v)-sf(x)-W0(x,v)*Lf(x)-v*P).exquo(ds)
  CS.append(nF)
 def coeff(P,n):
  return [T.from_dict({(j,):c for (i,j),c in P.items()if i==k})for k in range(n)]
 def det(A):
  if len(A)==1:return A[0][0]
  return sum(((-1)**i*v*det([r[:i]+r[i+1:]for r in A[1:]])for i,v in enumerate(A[0])),T.zero)
 c0,c1,c2=map(lambda P:coeff(P,4),CS)
 nc=coeff(N0,4)
 assert all(6*x+y-z==u for x,y,z,u in zip(c0,c1,c2,nc))
 rows=[nc,c0,c1]
 vv=[(-1)**i*det([r[:i]+r[i+1:]for r in rows])for i in range(4)]
 G=vv[0]
 for q in vv[1:]:G=G.gcd(q)
 assert G.degree()==0
 a0,a1,a2,a3=vv
 den=a1*a1-a0*a2;sn=a1*a2-a0*a3;pn=a2*a2-a1*a3
 g0=den.gcd(sn).gcd(pn)
 den=den.exquo(g0);sn=sn.exquo(g0);pn=pn.exquo(g0)
 R0=M.zero
 for lab,value in zip([rat(0),rat(1),rat(2),S],[rat(0),rat(1),rat(-4),ff(S)]):
  u=M(value)
  for v in [rat(0),rat(1),rat(2),S]:
   if v!=lab:u=u*(y-v)/(lab-v)
  R0+=u
 R1=y*(y-1)*(y-2)*(3*wh(S)/(2*ff(S)*(S-1)*(S-2)))
 wN=subs(W0)
 cc=(N*N-N*D*R0).exquo(y*y*(y-1))
 kk=(N*D*R1-rat(3,2)*y*D*wN).exquo(y*y*(y-1))
 tails=[(T.one,T.zero),(T.zero,T.one)]
 for _ in range(2,6):
  v,u=tails[-1];tails.append((-pn*u,den*v+sn*u))
 def rem(P):
  dd=coeff(P,6)
  return tuple(dd[i]*den**4+sum((dd[j]*tails[j][i]*den**(5-j)for j in range(2,6)),T.zero)for i in range(2))
 a,b=rem(cc);v,u=rem(kk)
 proj=a*u-b*v
 guard=den*pn*(sn*sn-4*pn*den)*(den-sn+pn)*(4*den-2*sn+pn)*(S*S*den-S*sn+pn)
 G=w*(1-w)*(1+w)*(1+w*(S-1))
 G*=sum((nc[i]*(w-1)**i*w**(3-i) for i in range(4)),T.zero)
 guard*=G
 assert proj!=0 and guard!=0
 while True:
  h=guard.gcd(proj)
  if h.degree()==0:break
  proj=proj.exquo(h)
 assert proj.degree()==1
 return proj

from flint import fmpz_mod_mpoly_ctx,fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
from itertools import permutations,combinations
from collections import Counter
p=1697;U=fmpz_mod_poly_ctx(p);D5=U([-1,20,-120,300,-330,132]);RR=sorted(int(a) for a,m in D5.roots())
M=fmpz_mod_mpoly_ctx.get(('y','z','d'),p); y,z,d=M.gens()
def inv(n):return pow(int(n)%p,-1,p)
def ff(x):return x*x*(2-x)
def wh(x):return x*x*(x-1)*(3*x-7)*inv(3)
def B(x,v):return [x,x*x,x**3,v,x**4+(x-1)*v*inv(5)]
def g(x,v):return [(x*x-v)*inv(2),(x**3-v)*inv(3),(x**4+(x-2)*v)*inv(4),(1-x)*v,(x**5+v*(x*x+x-3))*inv(5)]
def gcds(L):
 P=L[0]
 for q in L[1:]:P=P.gcd(q)
 return P
def sod(P):return P.degrees()
def gate(F,Z,N,D,S,y,z,RR,q):
 X=Z.gen();N0=N//X;zero=Z(0)
 f=lambda x:x*x*(2-x)
 B=lambda x,v:[x,x*x,x**3,v,x**4+(x-1)*v/5]
 gg=lambda x,v:[(x*x-v)/2,(x**3-v)/3,(x**4+(x-2)*v)/4,(1-x)*v,(x**5+v*(x*x+x-3))/5]
 donors=[(F(1),F(1)),(F(2),F(-4)),(F(2),F(0)),(S,f(S)),(S,F(0))]
 olds=[F(0),F(0),-F(4)/3,S*S*(S-1)*(3*S-7)/3,-S**3*(3*S*S-15*S+20)/12]
 cols=[B(a,b)for a,b in donors]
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
 row=lambda vals:[sum((vals[i]*Mi[i][j]for i in range(5)),F(0))for j in range(5)]
 drv=row([(x-1)*v for x,v in donors])
 W0=lambda x,v:dot(drv,gg(x,v))
 assert all(W0(x,v)[0]==w for (x,v),w in zip(donors,olds))
 targets=[lambda x,v:x**5,lambda x,v:x*x*v,W0]
 scalar=[lambda x:x**6/6,lambda x:0*x,lambda x:0*x]
 co=[row([a**5 for a,b in donors]),row([a*a*b for a,b in donors]),row(olds)]
 Vy=N(y)/D(y);Vz=N(z)/D(z)
 pair=[(y,Vy),(z,Vz)]
 dels=[(a-1)*b-dot(drv,B(a,b))[0]for a,b in pair]
 def ap(h):
  c=h(X,Z(0));v=h(X,Z(1))-c
  return D*c+N*v
 anchors=[F(1),F(2),S,y];Vas=[F(1),F(-4),f(S),Vy]
 def lag(Y):
  tot=zero
  for a,b in zip(anchors,Y):
   out=Z(b)
   for u in anchors:
    if u!=a:out=out*(X-u)/(a-u)
   tot=tot+out
  return tot
 def add_det(A,z):
  if len(A)==1:return A[0][0]
  return sum(((-1)**i*v*add_det([r[:i]+r[i+1:]for r in A[1:]],z)for i,v in enumerate(A[0])),z)
 base=[];more=[]
 for ff,sf,cf,L0 in zip(targets,scalar,co,[-1,3,0]):
  LS=(dot(cf,gg(S,F(0)))[0]-sf(S))/olds[-1]
  slope=(LS-L0)/(S-2)
  Lx=lambda a:L0+slope*(a-2)
  P=lag([(dot(cf,gg(a,v))[0]-sf(a)-Lx(a)*W0(a,v)[0])/v for a,v in zip(anchors,Vas)])
  res=lambda a,v:dot(cf,gg(a,v))-sf(a)-Lx(a)*W0(a,v)
  assert res(z,Vz)[0]==Vz*P(z)
  base.append((ap(res)-N*P)*q*D)
  more.append([(ff(a,b) if ff is not W0 else W0(a,b)[0])-dot(cf,B(a,b))[0]-Lx(X)*d for (a,b),d in zip(pair,dels)])
 ranks=lambda a: any(x[0](a)*y[1](a)-x[1](a)*y[0](a)!=0 for x,y in combinations(more,2))
 if not ranks(F(2)):return ('repeat2 loss',)
 if not ranks(S):return ('repeatS loss',)
 base.append(q*D*ap(W0)-N*(N-D*RR));more.append([Z(d) for d in dels])
 mat=[[u]+v for u,v in zip(base,more)]
 chart=X*X*(X-1)*(X-y)*(X-z)
 out=[]
 for A in combinations(mat,3):
  q,r=divmod(add_det(A,zero),chart);assert r==0;out.append(q)
 g=out[0]
 for ff in out[1:]:g=g.gcd(ff)
 return ('ok',tuple(f.degree()for f in out),g.degree())

def residue(a,b,exactp):
 t=a*inv(2)%p;S=b*inv(t)%p
 n=((U.gen()*D5)//((U.gen()-a)*(U.gen()-b))).compose(t*U.gen())
 N=M.from_dict({(i,0,0):int(c/n(1))for i,c in enumerate(n.coeffs())})
 D=1+d*(y-1)
 ps=[(1,1),(2,-4),(2,0),(S,ff(S)%p),(S,0)]
 hh=[0,0,-4*inv(3)%p,wh(S)%p,-S**3*(3*S*S-15*S+20)*inv(12)%p]
 cols=[B(a,b)for a,b in ps]
 invm=[[u[i]%p for u in cols]+[int(i==j)for j in range(5)]for i in range(5)]
 for i in range(5):
  j0=next(j for j in range(i,5)if invm[j][i]);invm[i],invm[j0]=invm[j0],invm[i]
  v=inv(invm[i][i]);invm[i]=[a*v%p for a in invm[i]]
  for j in range(5):
   if j!=i:invm[j]=[(x-invm[j][i]*y)%p for x,y in zip(invm[j],invm[i])]
 invm=[row[5:]for row in invm]
 Ddot=lambda a,b:sum((x*y for x,y in zip(a,b)),M.constant(0))
 get=lambda L:[sum(L[i]*invm[i][j]for i in range(5))%p for j in range(5)]
 df=get([(a-1)*b%p for a,b in ps])
 W0=lambda x,v:Ddot(df,g(x,v))
 assert all(int(W0(M.constant(a),M.constant(b))(0,0,0))%p==ww for (a,b),ww in zip(ps,hh))
 # W0 matches both paired affine lines, including their virtual zero values.
 Xcut=y*(y-1)*(y-2)*(y-S);J0=(y-1)*(y-2)*(y-S);N0=N//y
 CS=[]
 subs=lambda F:F(y,M.constant(0))*D+(F(y,M.constant(1))-F(y,M.constant(0)))*N
 for stage in range(3):
  target=[lambda x,v:x**5,lambda x,v:x*x*v,W0][stage]
  sf=[lambda x:x**6*inv(6),lambda x:x*0,lambda x:x*0][stage]
  oc=get([a**5%p for a,b in ps] if stage==0 else [a*a*b%p for a,b in ps]if stage==1 else hh)
  I=lambda x,v:Ddot(oc,g(x,v))
  base=(-1,3,0)[stage]
  Is=int(I(M.constant(S),M.constant(0))(0,0,0))
  vals=(Is-int(sf(S)))*inv(hh[-1])%p
  slope=(vals-base)*inv(S-2)%p
  Lf=lambda X:base+slope*(X-2)
  anchors=(1,2,S);Va=(1,-4,ff(S)%p)
  P=M.constant(0)
  for a1,b1 in zip(anchors,Va):
   vv=(int(I(M.constant(a1),M.constant(b1))(0,0,0))-sf(a1)-((base+slope*(a1-2))*hh[{1:0,2:1,S:3}[a1]]))*inv(b1)%p
   aa=M.constant(vv)
   for q in anchors:
    if q!=a1:aa=aa*(y-q)*inv(a1-q)
   P+=aa
  nf=subs(lambda x,v:I(x,v)-sf(x)-W0(x,v)*Lf(x)-v*P)
  nf,r=divmod(nf,Xcut);assert r==0;CS.append(nf)
 wN=subs(W0)
 R0=M.constant(0)
 for a1,v1 in zip((0,1,2,S),(0,1,-4,ff(S)%p)):
  rr=M.constant(v1)
  for b1 in (0,1,2,S):
   if b1!=a1:rr=rr*(y-b1)*inv(a1-b1)
  R0+=rr
 R1=y*(y-1)*(y-2)*(3*wh(S)*inv(2*ff(S)*(S-1)*(S-2)))
 cc,rr=divmod(N*N-N*D*R0,y*y*(y-1));assert rr==0
 kk,rr=divmod(N*D*R1-3*inv(2)*y*D*wN,y*y*(y-1));assert rr==0
 def polyD(O):
  return U([int(O.to_dict().get((0,0,j),0))for j in range(O.degrees()[2]+1)]) if O!=0 else U(0)
 def coeffs(P,n=4):
  return [polyD(M.from_dict({(0,0,k):v for (i,j,k),v in P.to_dict().items()if i==l and j==0}))for l in range(n)]
 def det(A):
  if len(A)==1:return A[0][0]
  return sum(((-1)**i*v*det([r[:i]+r[i+1:]for r in A[1:]])for i,v in enumerate(A[0])),U(0))
 u,K0,P0=coeffs(N0),coeffs(CS[0]),coeffs(CS[1])
 MM=[u,K0,P0]; vv=[(-1)**i*det([r[:i]+r[i+1:]for r in MM])for i in range(4)]
 G=vv[0]
 for q in vv[1:]:G=G.gcd(q)
 assert G.degree()==0
 vv=[q//G for q in vv]
 a0,a1,a2,a3=vv;den=a1*a1-a0*a2;sn=a1*a2-a0*a3;pn=a2*a2-a1*a3
 assert den.degree()>=0
 g0=den.gcd(sn).gcd(pn);den=den//g0;sn=sn//g0;pn=pn//g0
 tails=[(U(1),U(0)),(U(0),U(1))]
 for _ in range(2,6):
  a,b=tails[-1];tails.append((-pn*b,den*a+sn*b))
 def rem(P):
  dd=coeffs(P,6)
  return tuple(dd[i]*den**4+sum((dd[j]*tails[j][i]*den**(5-j)for j in range(2,6)),U(0))for i in range(2))
 aa,bb=rem(cc);ee,ffc=rem(kk)
 proj=aa*ffc-bb*ee
 guard=den*pn*(sn*sn-4*pn*den)*(den-sn+pn)*(4*den-2*sn+pn)*(S*S*den-S*sn+pn)
 idx=U.gen()
 ddisc=idx*(1-idx)*(1+idx)*(1+idx*(S-1))
 nnr=U([int(v[0])for v in u])
 G=ddisc
 for q,m in nnr.roots():G=G*(1+(q-1)*idx)
 guard=guard*G
 while True:
  h=guard.gcd(proj)
  if h.degree()==0:break
  proj=proj//h
 assert proj.degree()==exactp.degree()==1 and proj.monic()==exactp.monic()
 d0=proj.roots()[0][0]
 assert den(d0)!=0 and G(d0)!=0 and guard(d0)!=0
 T=U.gen();Q=T*T-sn(d0)/den(d0)*T+pn(d0)/den(d0)
 cc0=U([x(d0)for x in coeffs(cc,6)]);kk0=U([x(d0)for x in coeffs(kk,6)])
 assert Q.gcd(Q.derivative()).degree()==0 and Q.gcd(T*(T-1)*(T-2)*(T-S)*nnr*(1+d0*(T-1))*kk0).degree()==0
 F=fq_default_ctx(p,2,var='k'); Z=fq_default_poly_ctx(F);X=Z.gen()
 lift=lambda P:Z([F(int(x))for x in P.coeffs()])
 rr=lift(Q).roots();assert len(rr)==2 and all(m==1 for _,m in rr)
 (y0,_),(z0,_)=rr
 kr=lift(cc0)(y0)/lift(kk0)(y0)
 assert kr!=0 and kr!=-4 and lift(cc0)(z0)==kr*lift(kk0)(z0)
 DD=1+F(int(d0))*(X-1); NN=lift(U([int(v)for v in n.coeffs()]))/F(int(n(1)))
 Rr=lift(U([int(R0.to_dict().get((i,0,0),0))for i in range(4)]))+kr*lift(U([int(R1.to_dict().get((i,0,0),0))for i in range(4)]))
 assert gate(F,Z,NN,DD,F(S),y0,z0,Rr,-3*kr*X/2)==('ok',(5,4,4,4),0)

def symbolic_paired_identity():
 import sympy as sp
 S,x,v,z=sp.symbols('S x v z');q=sp.Rational
 ps=[(1,1),(2,-4),(2,0),(S,S*S*(2-S)),(S,0)]
 W=[0,0,-q(4,3),S*S*(S-1)*(3*S-7)/3,-S**3*(3*S*S-15*S+20)/12]
 B=lambda x,v:sp.Matrix([x,x*x,x**3,v,x**4+q(1,5)*(x-1)*v])
 g=lambda x,v:sp.Matrix([q(1,2)*(x*x-v),q(1,3)*(x**3-v),q(1,4)*(x**4+(x-2)*v),(1-x)*v,q(1,5)*(x**5+v*(x*x+x-3))])
 I=sp.Matrix.hstack(*(B(a,b)for a,b in ps)).inv()
 drv=sp.Matrix([[(a-1)*b for a,b in ps]])*I
 w0=lambda x,v:sp.cancel((drv*g(x,v))[0])
 ff=lambda x,v:6*x**5+x*x*v-w0(x,v)
 row=sp.Matrix([[6*a**5+a*a*b-u for (a,b),u in zip(ps,W)]])*I
 H=lambda a,v:sp.cancel((row*g(a,v))[0]-a**6)
 L0=H(2,0)/W[2];LS=H(S,0)/W[-1]
 L=lambda a:sp.cancel(((S-a)*L0+(a-2)*LS)/(S-2))
 Pi=sp.interpolate([(a,sp.cancel((H(a,b)-W[i]*L(a))/b))for i,(a,b) in [(0,ps[0]),(1,ps[1]),(3,ps[3])]],x)
 J=(x-1)*(x-2)*(x-S)
 assert sp.cancel(H(x,v)-w0(x,v)*L(x)-v*Pi-v*J)==0
 assert sp.cancel(ff(x,v)-(row*B(x,v))[0]-((x-1)*v-(drv*B(x,v))[0])*L(z)-5*x*J*(x-z))==0
 print('Combined paired-frame residual and actual adjacent donor coefficient: exact.',flush=True)
symbolic_paired_identity()
assert RR==[216,337,849,1361,1482] and len(D5.roots())==5
def red(v):
 assert int(v.denominator)%p!=0
 return int(v.numerator)*inv(v.denominator)%p
def phi(t,c):
 o=0
 for a in c.to_list():o=(o*t+red(a))%p
 return o
x=symbols('x');P=Poly(33*x**4-30*x*x+5,x)
assert P.is_irreducible
K4=QQ.algebraic_field(CRootOf(P.as_expr(),2));A4=(1+K4.unit)/2
a=sqrt((15-2*sqrt(15))/33);b=sqrt((15+2*sqrt(15))/33)
K8=QQ.algebraic_field(a+2*b);assert K8.mod.degree()==8
A8=(1+K8.from_sympy(a))/2;B8=(1+K8.from_sympy(b))/2
mid=inv(2);rs=[a for a in RR if a!=mid]
cases=[('midpoint first',K4,K4(1)/2,A4,[(mid,b,2*b-1)for b in rs]),
 ('midpoint second',K4,A4,K4(1)/2,[(a,mid,2*a-1)for a in rs]),
 ('reflected',K4,A4,1-A4,[(a,(1-a)%p,2*a-1)for a in rs]),
 ('cross',K8,A8,B8,[(a,b,2*a-1+2*(2*b-1))for a,b in permutations(rs,2)if (a+b)%p!=1])]
for label,K,a,b,places in cases:
 T=exact(K,a,b)
 for ar,br,t in places:
  v=0
  for q in K.mod.to_list():v=(v*t+red(q))%p
  assert v==0 and phi(t,a)==ar and phi(t,b)==br
  P=U([phi(t,T.get((i,),K.zero))for i in (0,1)])
  residue(ar,br,P)
 print(f'{label}: {len(places)} unit-led scale projections and original tenth exclusions.',flush=True)
