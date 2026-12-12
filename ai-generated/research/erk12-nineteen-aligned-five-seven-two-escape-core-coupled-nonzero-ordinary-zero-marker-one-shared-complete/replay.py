#!/usr/bin/env python3
# All real simple-a cubic multipliers with one shared and two nonfixed roots.
from sympy import QQ, GF, Poly, CRootOf, symbols
from sympy.polys.rings import ring
from itertools import combinations
def proj(K,a):
 R,r=ring('z',K); XR,x=ring('x',K)
 t=a/K(2);D5=132*x**5-330*x**4+300*x**3-120*x*x+20*x-1
 P=(x*D5).exquo(x-a); N=sum((c*t**i[0]*x**i[0]for i,c in P.items()),XR.zero)
 m=N.evaluate(x,K.one);assert m!=K.zero;N=N/m
 H=(N-x*x*(2-x)).exquo(x*(x-1)); A0,B0,C0,H0=(H[(i,)]for i in [3,2,1,0])
 assert A0!=K.zero and H0!=K.zero
 H2=H.evaluate(x,K(2));assert H2!=K.zero
 k=-H2/H0
 L=2*r*(2-r); C=r*(2-(1+k)*r); B=-2*H0*(2-r)
 alpha=B*(2*C-3*L/2)-2*(B0+A0*(3+r))*L*L
 beta=(2+2*B0+4*A0*(1+r))*L*L+B*(2*C+(3*L-8*C)*r/2)
 Det=L*alpha+C*beta
 Sn=2*Det+C*r*(beta+2*alpha)
 Pn=r*(beta+2*alpha)*L
 skip=L*Det*Pn*(Sn*Sn-4*Pn*Det)*(Det-Sn+Pn)*(r*r*Det-r*Sn+Pn)
 def sat(P,G):
  assert P!=0 and G!=0
  while True:
   c=P.gcd(G)
   if c.degree()==0:return P
   P=P.exquo(c)
 sai=sat(Det,L); sbi=sat(r*(beta+2*alpha),L)
 def add(X,Y):
  return [(X[i] if i<len(X) else R.zero)+(Y[i] if i<len(Y) else R.zero) for i in range(max(len(X),len(Y)))]
 def scl(X,t):return [x*t for x in X]
 def mul(X,Y):
  out=[R.zero]*(len(X)+len(Y)-1)
  for i,c in enumerate(X):
   for k,u in enumerate(Y):out[i+k]+=c*u
  return out
 J=[-B*r,B]; D0=mul([-R.one,R.one],J)
 D1=add([L*L],add(scl([-R.one,R.one],-B*C-(B0+3*A0)*L*L),scl([R.one,-2*R.one,R.one],-A0*L*L)))
 A00=[R.zero,-2*R.one];A01=[-L,25*C-21*L/2,-10*C+9*L/2]
 Q0=[R.zero,-2*R.one,R.one];Q1=[L,-C]
 U0=-2*R.one;U1=7*C-3*L
 E0=scl(add(add(scl([R.zero]+mul(D0,D1),4),mul(J,add(mul(D0,A01),mul(D1,A00)))),mul(mul([-R.one,R.one],add(scl(Q0,U1),scl(Q1,U0))),mul(J,J))),L)
 E1=add(add(scl([R.zero]+mul(D1,D1),2),mul(mul(J,D1),A01)),mul(mul([-R.one,R.one],scl(Q1,U1)),mul(J,J)))
 gg=Det.gcd(Sn).gcd(Pn)
 dd=Det.exquo(gg); sp=Sn.exquo(gg); pp=Pn.exquo(gg)
 uv=[(R.one,R.zero),(R.zero,R.one)]
 for i in range(2,6):
  u,v=uv[-1];uv.append((-pp*v,dd*u+sp*v))
 def red(E,k):
  z=(E[0] if k==0 else E[1])*dd**4
  for i in range(2,len(E)):z+=E[i]*uv[i][k]*dd**(5-i)
  return z
 NN=[]
 for q in (0,1):
  rr=[red(E0,q),red(E1,q)]
  c=rr[0].gcd(rr[1]).gcd(skip)
  while c.degree()!=0:
   rr=[p.exquo(c)for p in rr]
   c=rr[0].gcd(rr[1]).gcd(skip)
  NN.append(rr)
 res=NN[0][0]*NN[1][1]-NN[0][1]*NN[1][0]
 P0=sat(res,skip)
 return P0,NN,(sai,sbi),(N,A0,B0,C0,H0,k,L,C,B,alpha,beta,Det,Sn,Pn,skip)

def drop(K,a):
 R,r=ring('d',K); XR,x=ring('x',K)
 t=a/K(2); F=x*(132*x**5-330*x**4+300*x**3-120*x*x+20*x-1)
 P=F.exquo(x-a);N=sum((c*t**i[0]*x**i[0]for i,c in P.items()),XR.zero)
 N=N/N.evaluate(x,K.one);f=x*x*(2-x)
 H=(N-f).exquo(x*(x-1)); A,B,C,J0=(H[(i,)]for i in [3,2,1,0])
 assert A!=K.zero and J0!=K.zero
 g=-A;L=B+r+3*A; e=-C+2*r+2*A;j=R(J0)
 U=7*e-3*j-16*L; Ga=20*L-8*e+3*j; Q2=4*L-2*e+j
 D=[1-r+g,r-2*g,R(g)]
 ell=(1+r+g-Ga/4)/g-4
 a0=3*e-6*L;b0=-3*j;c0=-6*j
 den=2*a0+b0;s=c0-a0*ell;p=2*s+ell*den
 def add(X,Y):
  return [(X[i] if i<len(X) else R.zero)+(Y[i] if i<len(Y) else R.zero) for i in range(max(len(X),len(Y)))]
 def scl(X,t):return [x*t for x in X]
 def mul(X,Y):
  out=[R.zero]*(len(X)+len(Y)-1)
  for i,c in enumerate(X):
   for k,u in enumerate(Y):out[i+k]+=c*u
  return out
 Q=[j,-e,L]; A0=[-j,25*e-21*j/2-52*L,-10*e+9*j/2+20*L]
 P=add(add(scl([R.zero]+mul(D,D),2),mul(D,A0)),scl(mul([-R.one,R.one],Q),U))
 assert len(P)==6
 guard=L*Q2*U*(e*e-4*j*L)*(1+r+g)*(1-r+g)
 uv=[(R.one,R.zero),(R.zero,R.one)]
 for i in range(2,6):
  u,v=uv[-1];uv.append((-p*v,den*u+s*v))
 rem=[]
 for k in range(2):
  z=(P[0] if k==0 else P[1])*den**4
  for i in range(2,6):z+=P[i]*uv[i][k]*den**(5-i)
  assert z!=0
  while True:
   c=z.gcd(guard)
   if c.degree()==0:break
   z=z.exquo(c)
  rem.append(z)
 return rem


def det(A,z):
 if len(A)==1:return A[0][0]
 return sum(((-1)**i*v*det([r[:i]+r[i+1:]for r in A[1:]],z)for i,v in enumerate(A[0])),z)
def gate(F,Z,N,D,e,j,S,R,y,z,Vy,Vz,RR,q):
 X=Z.gen();zero=Z(0)
 f=lambda x:x*x*(2-x)
 W0=lambda x,v:(-x**3*(3*x*x-15*x+20)+(14-3*x*x-3*x)*v)/12
 B=lambda x,v:[x,x*x,x**3,v,x**4+(x-1)*v/5]
 gg=lambda x,v:[(x*x-v)/2,(x**3-v)/3,(x**4+(x-2)*v)/4,(1-x)*v,(x**5+v*(x*x+x-3))/5]
 donors=[(F(1),F(1)),(F(2),F(-4)),(F(2),F(0)),(S,f(S)),(R,f(R))]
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
 row=lambda ff:[sum((ff(a,b)*Mi[i][j]for i,(a,b) in enumerate(donors)),F(0))for j in range(5)]
 targets=[lambda x,v:x**5,lambda x,v:x*x*v,W0]
 scalar=[lambda x:x**6/6,lambda x:0*x,lambda x:0*x]
 co=[row(ff)for ff in targets];drv=row(lambda x,v:(x-1)*v)
 pair=[(y,Vy),(z,Vz)]
 def donor_delta(x,v):
  d=(x-1)*v-dot(drv,B(x,v))[0]
  assert d==F(5)*(x-2)*(v-f(x))/4
  return d
 dels=[donor_delta(a,b)for a,b in pair]
 def ap(h):
  c=h(X,Z(0));v=h(X,Z(1))-c
  return D*c+N*v
 anchors=[F(1),F(2),S,R]
 Vas=[F(1),F(-4),f(S),f(R)]
 def lag(Y):
  tot=zero
  for a,b in zip(anchors,Y):
   out=Z(b)
   for u in anchors:
    if u!=a:out=out*(X-u)/(a-u)
   tot=tot+out
  return tot
 G3=lag([(a-2)*W0(a,b)/b for a,b in zip(anchors,Vas)])
 K=(y-2)*W0(y,Vy)-Vy*G3(y)
 if K==0:return ('K8',)
 base=[];more=[]
 for ff,sf,cf,L0 in zip(targets,scalar,co,[-1,3,0]):
  P0=lag([(dot(cf,gg(a,b))[0]-sf(a)-L0*W0(a,b))/b for a,b in zip(anchors,Vas)])
  slope=(dot(cf,gg(y,Vy))[0]-sf(y)-L0*W0(y,Vy)-Vy*P0(y))/K
  assert dot(cf,gg(z,Vz))[0]-sf(z)-L0*W0(z,Vz)-Vz*P0(z)==slope*((z-2)*W0(z,Vz)-Vz*G3(z))
  base.append(ap(lambda x,v:dot(cf,gg(x,v))-sf(x)-L0*W0(x,v)-v*P0-slope*((x-2)*W0(x,v)-v*G3))*q*D)
  more.append([ff(a,b)-dot(cf,B(a,b))[0]-(L0+slope*(X-2))*d for (a,b),d in zip(pair,dels)])
 caps=[(a[0](2)*b[1](2)-a[1](2)*b[0](2)) for a,b in combinations(more,2)]
 if not any(u!=0 for u in caps):return ('repeat2 rankloss',)
 base.append(q*D*ap(W0)-N*(N-D*RR));more.append([Z(v)for v in dels])
 matrix=[[b]+m for b,m in zip(base,more)]
 olds=X*X*(X-1)*(X-S)*(X-R)*(X-y)*(X-z)
 polys=[]
 for qq in combinations(matrix,3):
  d=det(qq,zero)
  q0,r0=divmod(d,olds)
  assert r0==0
  polys.append(q0)
 lens=tuple(q0.degree()for q0 in polys)
 g=polys[0]
 for q0 in polys[1:]:g=g.gcd(q0)
 return ('success',lens,g.degree(),tuple((p.degree(),m)for p,m in g.factor()[1]))


from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx
p=1609;G=GF(p);Cp=fmpz_mod_poly_ctx(p);D5=Cp([-1,20,-120,300,-330,132])
assert sorted((int(a),m)for a,m in D5.roots())==[(256,1),(464,1),(805,1),(1146,1),(1354,1)]
def redact(K,a,pp):
 def red(v):
  assert G(v.denominator)!=G.zero
  return G(v.numerator)/G(v.denominator)
 if K==QQ:
  return [int(red(pp.get((i,),K.zero)))for i in range(pp.degree()+1)]
 def phi(c):
  v=G.zero
  for d in c.to_list():v=v*G(a)+red(d)
  return v
 return [int(phi(pp.get((i,),K.zero)))for i in range(pp.degree()+1)]
def fixture(K,a,places):
 P,NN,sg,parts=proj(K,a)
 (N,A0,B0,C0,H0,k,L,C,B,al,be,DD,Sn,Pn,skip)=parts
 assert P.degree()==8 and [q.degree()for q in sg]==([3,0] if K==QQ else [3,1])
 dn=NN[0][1]; num=-NN[0][0]
 Gu=(7*C-3*L)*num-2*L*dn
 Gc=num*DD-Pn*dn
 assert P.gcd(dn).degree()==0
 Hunit=P.gcd(Gu); Hclock=P.gcd(Gc)
 assert Hunit.degree()==Hclock.degree()==3 and Hunit.gcd(Hclock).degree()==0
 true=P.exquo(Hunit*Hclock);assert true.degree()==2
 drop_lins=drop(K,a);assert [f.degree()for f in drop_lins]==[1,1]
 assert all(f.degree()>=0 for f in sg)
 for aa in places:
  def q0(f):return Cp(redact(K,aa,f))
  sgp=[q0(f)for f in sg]; dl=[q0(f)for f in drop_lins]
  assert [f.degree()for f in sgp]==[f.degree()for f in sg] and sgp[0].gcd(sgp[1]).degree()==0
  assert [g.degree()for g in dl]==[1,1] and dl[0].gcd(dl[1]).degree()==0
  assert q0(Hunit).degree()==q0(Hclock).degree()==3
  assert q0(Hunit).gcd(q0(Hclock)).degree()==0
  T=q0(true);assert T.degree()==2 and T.gcd(T.derivative()).degree()==0
  assert T.gcd(q0(dn*skip)).degree()==0
  F=fq_default_ctx(p,4,var='r'); Z=fq_default_poly_ctx(F); X=Z.gen()
  def lift(g):return Z([F(c)for c in redact(K,aa,g)])
  def cof(c):
   P0=N.ring(c)
   return lift(P0)[0]
  poly=lift(true); ws=poly.roots()
  assert len(ws)==2 and all(mult==1 for _,mult in ws)
  for w,m in ws:
   j=lift(num)(w)/lift(dn)(w)
   assert j!=0 and all(lift(c)(w)+lift(d)(w)*j==0 for c,d in NN)
   c=lift(C)(w)/lift(L)(w);e=2+c*j
   den=lift(DD)(w);assert den!=0
   s=lift(Sn)(w)/den;qprod=lift(Pn)(w)/den
   assert s==2+c*qprod
   Uu=7*e-3*j-16
   assert Uu!=0 and 4-2*e+j!=0 and e*e-4*j!=0
   old=(X*X-e*X+j).roots();new=(X*X-s*X+qprod).roots()
   assert len(old)==len(new)==2 and all(mult==1 for _,mult in old+new)
   (S,_),(R,_)=old;(y,_),(z,_)=new
   assert S not in (F(0),F(1),F(2),R) and R not in (F(0),F(1),F(2))
   assert y not in (F(0),F(1),F(2),S,R,z) and z not in (F(0),F(1),F(2),S,R)
   An=-cof(H0)/(w*j); g=An-cof(A0);d=-An*(e+w)-cof(B0)+3*g
   D=1+d*(X-1)+g*(X-1)**2;Nv=lift(N)
   assert all(D(x)!=0 for x in (F(0),F(2),S,R,y,z)) and g!=0
   assert Nv(S)==D(S)*S*S*(2-S) and Nv(R)==D(R)*R*R*(2-R)
   Vy=Nv(y)/D(y); Vz=Nv(z)/D(z)
   assert Vy!=0 and Vz!=0
   RR=X*X*(2-X)+2*X*(X-1)*(X-2-Uu)/Uu;qX=6*(4-2*e+j)*X/Uu
   for xp,vp in ((y,Vy),(z,Vz)):
    assert vp*vp-vp*RR(xp)==qX(xp)*(-xp**3*(3*xp*xp-15*xp+20)+(14-3*xp*xp-3*xp)*vp)/12
   assert gate(F,Z,Nv,D,e,j,S,R,y,z,Vy,Vz,RR,qX)==('success',(5,4,4,4),0,())
  print(f'Place {aa}: singular and degree-drop gates; two live ordinary candidates fail original ninth-to-tenth advance.',flush=True)
x=symbols('x');P=Poly(66*x**4-132*x**3+84*x*x-18*x+1,x)
assert P.is_irreducible and P.gcd(P.diff()).degree()==0
K=QQ.algebraic_field(CRootOf(P.as_expr(),0))
fixture(QQ,QQ(1,2),[805]);fixture(K,K.unit,[256,464,1146,1354])
