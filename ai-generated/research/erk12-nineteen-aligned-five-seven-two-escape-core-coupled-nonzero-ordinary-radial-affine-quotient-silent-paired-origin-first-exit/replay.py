#!/usr/bin/env python3
# Silent literal origin: paired-frame row checks, finite chronology and tenth rank.
from flint import fmpz_mod_poly_ctx
from itertools import permutations
from collections import Counter
iv=lambda a:pow(int(a)%P,-1,P); n=lambda a:int(a)%P
f=lambda x:x*x*(2-x)
wh=lambda x:x*x*(x-1)*(3*x-7)*iv(3)
def beta(x,v):return [x,x*x,x**3,v,x**4+(x-1)*v*iv(5)]
def gg(x,v):return [(x*x-v)*iv(2),(x**3-v)*iv(3),(x**4+(x-2)*v)*iv(4),(1-x)*v,(x**5+v*(x*x+x-3))*iv(5)]
def lag(nodes,vals):
 v=zero
 for a,z in zip(nodes,vals):
  p=C(z)
  for u in nodes:
   if u!=a:p=p*(X-u)*iv(a-u)
  v+=p
 return v
def setup(S):
 J=(X-1)*(X-2)*(X-S)
 ps=[(1,1),(2,-4),(2,0),(S,n(f(S))),(S,0)]
 hh=[0,0,n(-4*iv(3)),n(wh(S)),n(-S**3*(3*S*S-15*S+20)*iv(12))]
 bs=[beta(*p)for p in ps]
 M=[[n(b[i]) for b in bs]+[int(i==j)for j in range(5)]for i in range(5)]
 for i in range(5):
  k=next(k for k in range(i,5)if M[k][i]); M[i],M[k]=M[k],M[i]
  M[i]=[n(a*iv(M[i][i]))for a in M[i]]
  for k in range(5):
   if k!=i:M[k]=[n(a-M[k][i]*b)for a,b in zip(M[k],M[i])]
 M=[row[5:] for row in M]
 interp=lambda L:[n(sum(L[i]*M[i][j]for i in range(5)))for j in range(5)]
 dot=lambda a,b:sum(u*v for u,v in zip(a,b))
 dp=interp([(a-1)*b for a,b in ps])
 W=lambda x,v:dot(dp,gg(x,v))
 ev=lambda A,x: A(x) if isinstance(A,type(X)) else n(A)
 assert all(n(W(*p))==w for p,w in zip(ps,hh))
 co=[interp([a**5 for a,b in ps]),interp([a*a*b for a,b in ps]),interp(hh)]
 sf=[lambda x:x**6*iv(6),lambda x:0*x,lambda x:0*x]
 F=[lambda x,v:x**5,lambda x,v:x*x*v,W]
 Lv=[]; Pv=[]; A=[]; B=[]
 for i in range(3):
  I=lambda x,v:dot(co[i],gg(x,v))
  L0=[-1,3,0][i];LS=n((I(S,0)-sf[i](S))*iv(hh[-1]))
  L=L0+(LS-L0)*(X-2)*iv(S-2)
  m=[1,2,S]; av=[1,-4,n(f(S))]; wv=[hh[0],hh[1],hh[3]]
  V=lag(m,[n((I(a,b)-sf[i](a)-L(a)*w0)*iv(b))for a,b,w0 in zip(m,av,wv)])
  cs=lambda x,v:I(x,v)-sf[i](x)-W(x,v)*L-v*V
  a=cs(X,0);b=cs(X,1)-a
  A.append(a);B.append(b);Lv.append(L);Pv.append(V)
 assert 6*A[0]+A[1]-A[2]==0 and 6*B[0]+B[1]-B[2]==J
 R0=lag([0,1,2,S],[0,1,-4,n(f(S))])
 R1=lag([0,1,2,S],[0,0,0,n(3*S*wh(S)*iv(2*f(S)))])
 Delta=lambda x,v:(x-1)*v-dot(dp,beta(x,v))
 def E(i,x,v,z): return F[i](x,v)-dot(co[i],beta(x,v))-ev(Lv[i],z)*Delta(x,v)
 return J,W,Lv,Pv,A,B,R0,R1,Delta,E


from sympy import symbols, Poly
t0,z0=symbols('t z'); d0=132*z0**5-330*z0**4+300*z0**3-120*z0**2+20*z0-1
aa=d0.subs(z0,2*t0);bb0=d0.subs(z0,t0);Q0=16*bb0-5*aa;D0=3*aa
R0=16*sum(Poly(d0,z0).nth(i)*(t0*Q0)**i*D0**(5-i)for i in range(6))-aa*Q0**3*(3*Q0*Q0-15*Q0*D0+20*D0*D0)
sc=Poly(R0,t0).exquo(Poly((Q0-D0)*(Q0-2*D0),t0)).primitive()[1]
assert sc.degree()==20 and sc.is_irreducible
m19=fmpz_mod_poly_ctx(19)
bar=m19([int(sc.nth(i))for i in range(21)])
assert bar.degree()==20 and bar.is_irreducible()
P=1609
C=fmpz_mod_poly_ctx(P); X=C.gen(); zero=C(0); D=C([-1,20,-120,300,-330,132])
pp=C([int(sc.nth(i)) for i in range(21)])
t=1263
assert pp.degree()==20 and pp(t)==0 and pp.derivative()(t)!=0
a=n(D(2*t)); b=n(D(t))
assert a!=0 and b!=0
S=n((16*b-5*a)*iv(3*a))
assert S==872 and S not in (0,1,2) and n(f(S))!=0
assert n(16*D(n(t*S))-a*S**3*(3*S*S-15*S+20))==0
def det(A):
 return sum(A[0][i]*(A[1][(i+1)%3]*A[2][(i+2)%3]-A[1][(i+2)%3]*A[2][(i+1)%3]) for i in range(3))

J,W,Lv,Pv,AA,BB,R0,R1,Delta,E=setup(S)
PP=D.compose(t*X)*(-4*iv(3*a))
m0=iv(3)+(X-2)*(S+3)*iv(4)
assert m0+W(X,1)-W(X,0)==(X-2)*(X-S)
N,rem=divmod(PP-W(X,0),(X-2)*(X-S))
assert rem==0 and N.degree()==3 and N(1)==1

def det3(A):
 return sum(A[0][i]*(A[1][(i+1)%3]*A[2][(i+2)%3]-A[1][(i+2)%3]*A[2][(i+1)%3]) for i in range(3))
Pq=[]
for ai,bi in zip(AA,BB):
 q,r=divmod(ai+N*bi,J)
 assert r==0 and q.degree()<=3
 Pq.append(q)
mat=[[n(f[k])for k in range(4)]for f in (N,Pq[0],Pq[1])]
r0,r1,r2,r3=[n((-1)**i*det3([row[:i]+row[i+1:]for row in mat]))for i in range(4)]
delta=n(r1*r1-r0*r2);assert delta!=0
s0=n((r1*r2-r0*r3)*iv(delta)); pi=n((r2*r2-r1*r3)*iv(delta))
T=X**2-s0*X+pi
assert T==X**2+625*X+18 and T.is_irreducible()
assert N(0)==376
assert Delta(X,0)==-5*X*J and Delta(X,1)==Delta(X,0)
assert E(0,0,1,X)==0 and E(1,0,1,X)==2*S
cut=(X-1)*(X-2)**2*(X-S)**2
gcd=zero
for i in range(3):
 pol=N*(X-2)*(X-S)*E(i,X,N,X)+AA[i]*Delta(X,N)
 q,r=divmod(pol,cut)
 assert r==0 and q.degree()==5
 gcd=gcd.gcd(q)
assert gcd.degree()==0
print('Silent paired affine: no common later clock; exact nonorigin secant and head-independent donor rebate verified.')
from flint import fq_default_ctx,fq_default_poly_ctx
from functools import reduce
def det(m):
 return sum(((-1)**sum(p[i]>p[j]for i in range(len(p))for j in range(i+1,len(p))) *
  reduce(lambda a,b:a*b,(m[i][j]for i,j in enumerate(p)),Z(1))
             for p in permutations(range(len(m)))),zero)

def reduce_rows(rows):
 n=0
 for i in range(3):
  indices=[l for l in range(n,4) if rows[l][i]!=0]
  if not indices:continue
  l=indices[0];rows[l],rows[n]=rows[n],rows[l]
  u=rows[n][i];rows[n]=[q/u for q in rows[n]]
  for h in range(4):
   if h!=n:
    q=rows[h][i];rows[h]=[a-q*b for a,b in zip(rows[h],rows[n])]
  n+=1
 return n,rows

originell=[n(b(0)*iv(J(0)))for b in BB]
Oeq,orem=divmod(Pq[0]-originell[0]*N,X)
assert orem==0 and Oeq.degree()==2 and Oeq.monic()==X**2+78*X+816 and Oeq.is_irreducible()
p=P;Z0=C;X0=X
EC=[E(i,X,0,X)for i in range(3)]
EV=[E(i,X,1,X)-ec for i,ec in enumerate(EC)]
wv=W(X,1)-W(X,0);w0=W(X,0)
F=fq_default_ctx(P,2,var='u');Z=fq_default_poly_ctx(F);X=Z.gen();zero=Z(0)
lift=lambda p:Z([F(int(c))for c in p.coeffs()])
N,J,TT,OO,ds,wv,w0=[lift(a)for a in (N,J,T,Oeq,Delta(X0,0),wv,w0)]
A=[lift(a)for a in AA]; B=[lift(a)for a in BB];L=[lift(a)for a in Lv];EC=[lift(a)for a in EC]; EV=[lift(a)for a in EV]
def E0(i,x,v,Z):return EC[i](x)+EV[i](x)*v+(L[i](x)-L[i].compose(Z))*ds(x) if isinstance(Z,type(J)) else EC[i](x)+EV[i](x)*v+(L[i](x)-L[i](Z))*ds(x)
assert ds==-5*X*J
a=S
RU=Z((3*S-7)*iv(3*S*(S-2)))*X*(X-1)*(X-2)
R0q,R1q=lift(R0),lift(R1)

def inverse(A):
 n=len(A);M=[r[:]+[F(i==j)for j in range(n)]for i,r in enumerate(A)]
 for i in range(n):
  c=next((k for k in range(i,n) if M[k][i]!=0),None)
  if c is None:return None
  M[i],M[c]=M[c],M[i]
  u=M[i][i];M[i]=[j/u for j in M[i]]
  for c in range(n):
   if c!=i:
    u=M[c][i];M[c]=[p-u*q for p,q in zip(M[c],M[i])]
 return [q[n:]for q in M]
def solveMat(A,g):
 B=inverse(A)
 if B is None:return None
 return [sum((u*v for u,v in zip(r,g)),F(0))for r in B]
def betaA(x,v):return [x,x*x,x**3,v,x**4+(x-1)*v/5]
def ggA(x,v):return [(x*x-v)/2,(x**3-v)/3,(x**4+(x-2)*v)/4,(1-x)*v,(x**5+v*(x*x+x-3))/5]
def dot(a,b):return sum((x*y for x,y in zip(a,b)),zero)
def primitivePhi(x):
 T0=F(t)*x
 return 132*T0**7/7-330*T0**6/6+300*T0**5/5-120*T0**4/4+20*T0**3/3-T0**2/2
def explore12():
 global count12
 pS=F(a); k5=kq
 f=lambda x:x*x*(2-x); wh=lambda x:x*x*(x-1)*(3*x-7)/3
 k7=rR(pS)+qq(pS)*wv(pS)-f(pS)
 assert k7!=f(pS) and k5!=-4
 base=[(F(1),F(1),F(0)),(F(2),F(-4),F(0)),(F(2),k5,-(k5+4)/3),
        (pS,f(pS),wh(pS)),(pS,k7,w0(pS)+wv(pS)*k7)]
 M=[[b[i]for b in [betaA(x,v)for x,v,w in base]]for i in range(5)]
 IM=inverse(M);assert IM is not None
 def fit(fn):
  vals=[fn(x,v,w)for x,v,w in base]
  return [sum((vals[i]*IM[i][j]for i in range(5)),F(0))for j in range(5)]
 early=base+[(yy,vy,w0(yy)+wv(yy)*vy),(zz,vz,w0(zz)+wv(zz)*vz),(xi,vx,w0(xi)+wv(xi)*vx)]
 taps=[[],[],[],[],[],[],[typetap],[t8,F(0)]]
 for xx,mul in nSQ.roots():
  Vx=num(xx)/den(xx)
  agg=K(xx)*(N(xx)-Vx)
  t9x=agg*(xx-xi)/((zz-xi)*ds(zz))
  t10x=agg*(zz-xx)/((zz-xi)*ds(xi))
  t8x=-(A[1](xx)+Vx*(B[1](xx)-ell[1]*J(xx))+t9x*E0(1,zz,vz,xx)+t10x*E0(1,xi,vx,xx))/E0(1,yy,vy,xx)
  Wx=w0(xx)+wv(xx)*Vx+agg
  nds=early+[(xx,Vx,Wx)]; ntaps=taps+[[t8x,t9x,t10x]]
  assert all(A[i](xx)+Vx*(B[i](xx)-ell[i]*J(xx))+t8x*E0(i,yy,vy,xx)+t9x*E0(i,zz,vz,xx)+t10x*E0(i,xi,vx,xx)==0 for i in range(3))
  im7=[[v*x**j for j in range(5)]+[w*x**j for j in range(3)]+[primitivePhi(x)] for x,v,w in nds]
  assert inverse(im7) is not None
  don=nds[5:]
  mat12=[]
  for i,li in enumerate(ell):
   ecs=[E0(i,x,v,X)+int(i==2)*(w-w0(x)-wv(x)*v) for x,v,w in don]
   mat12.append([B[i]-li*J,*ecs,A[i]])
  mat12.append([K,*[Z(ds(x))for x,v,w in don],-K*N])
  for idx,fn in enumerate([lambda x,v,w:x**6,lambda x,v,w:x**3*v,lambda x,v,w:x*w]):
   basefit=fit(fn)
   sigma=lambda x:x**7/7 if idx==0 else x*0
   F0=dot(basefit,ggA(X,F(0)));FV=dot(basefit,ggA(X,F(1)))-F0
   deltaF=[(fn(x,v,w)-dot(basefit,betaA(x,v)))[0] for x,v,w in don]
   vals=[F0(x)+FV(x)*v+sum((a*b for a,b in zip(tt,deltaF)),F(0))-sigma(x) for (x,v,w),tt in zip(nds,ntaps)]
   ps=solveMat(im7,vals);assert ps is not None
   p4=Z(ps[:5]);q2=Z(ps[5:8]);jF=primitivePhi(X)*ps[8]
   D0=F0-sigma(X)-w0*q2-jF;D1=FV-p4-wv*q2
   mat12.append([D1,*[fF-ds(x)*q2 for (x,v,w),fF in zip(don,deltaF)],D0])
  # In each augmented minor keep the original marker rows and the 3 real earlier grade-six reads if possible.
  pols=[]
  for iii in range(7):
   minor=det([row for j,row in enumerate(mat12)if j!=iii])
   pols.append(minor)
  gcd=zero
  for P in pols:gcd=gcd.gcd(P)

  assert pols[4].degree()==11
  cut=(X-1)*(X-2)**2*(X-pS)**2
  for x,v,w in don:cut=cut*(X-x)
  resid,rm=divmod(pols[4],cut);assert rm==0 and resid.degree()==2
  def rr5(ZZ):
   mat=[[v(ZZ)for v in row]for row in mat12]
   n=0
   for i in range(5):
    ind=next((k for k in range(n,7) if mat[k][i]!=0),None)
    if ind is None:continue
    mat[n],mat[ind]=mat[ind],mat[n]
    y=mat[n][i];mat[n]=[a/y for a in mat[n]]
    for h in range(7):
     if h!=n:
      y=mat[h][i];mat[h]=[a-y*b for a,b in zip(mat[h],mat[n])]
    n+=1
   return n,mat

  vp=xx
  mats=mat12[:5]
  numM=[[p(vp)for p in row[:5]]for row in mats]
  vt=solveMat(numM,[-row[5](vp)for row in mats]);assert vt is not None
  vd=solveMat(numM,[-sum((fun.derivative()(vp)*v for fun,v in zip(row[:5],vt)),row[5].derivative()(vp))for row in mats])
  V=vt[0];Vp=vd[0]
  W=w0(vp)+wv(vp)*V+sum((T*ds(u)for T,(u,v,w) in zip(vt[1:],don)),F(0))
  Wp=w0.derivative()(vp)+wv.derivative()(vp)*V+wv(vp)*Vp+sum((T*ds(u)for T,(u,v,w) in zip(vd[1:],don)),F(0))
  diff=2*V*Vp-Vp*rR(vp)-V*rR.derivative()(vp)-qq.derivative()(vp)*W-qq(vp)*Wp
  assert V==Vx and W==Wx and diff!=0

  for xx0,v0 in [(F(1),F(1)),*[(x,v)for x,v,w in don]]:
   rank,rows=rr5(xx0)
   assert rank==5 and all(row[-1]==0 for row in rows[rank:]) and -rows[0][-1]==v0
  roots=resid.roots()
  assert len(roots)==2 and all(mu==1 for x,mu in roots)
  assert sum(x==xx for x,mu in roots)==1
  for x,mu in roots:
   rank,rows=rr5(x)
   assert rank==5 and all(row[-1]==0 for row in rows[rank:])
   V2,Ts=-rows[0][-1],[-r[-1]for r in rows[1:5]]
   W2=w0(x)+wv(x)*V2+sum((T*ds(q)for T,(q,v,w) in zip(Ts,don)),F(0))
   res=V2*V2-V2*rR(x)-qq(x)*W2
   assert (res==0)==(x==xx)
  count12+=1

count12=0
for typ,Qp,ye in [('origin-first',OO,True),('untapped',TT,False)]:
 rts=[u for u,m in Qp.roots()if m==1];assert len(rts)==2
 for ii,zz in enumerate(rts):
  yy=F(0) if ye else rts[1-ii]
  vy,vz=N(yy),N(zz)
  ell=[(ca(yy)+vy*cb(yy))/(vy*J(yy))for ca,cb in zip(A,B)]
  typetap=F(0)
  if ye:
   typetap=(ell[1]*vz*J(zz)-A[1](zz)-vz*B[1](zz))/E0(1,yy,vy,zz)
   assert typetap!=0
  assert ds(yy)*typetap==0
  mat=[]
  for i,l in enumerate(ell):
   assert A[i](zz)+vz*(B[i](zz)-l*J(zz))+typetap*E0(i,yy,vy,zz)==0
   mat.append([B[i]-l*J,E0(i,yy,vy,X),E0(i,zz,vz,X),A[i]])
  K=(X-2)*(X-a)
  mat.append([K,Z(ds(yy)),Z(ds(zz)),-K*N])
  M=det(mat)
  cut=(X-1)*(X-2)**2*(X-a)**2*(X-yy)*(X-zz)
  rr,rm=divmod(M,cut)
  assert rm==0 and M.degree()==9 and rr.degree()==2 and rr(0)!=0
  rrts=[x for x,m in rr.roots()if m==1]
  assert len(rrts)==2
  for x,v,ty in [(F(1),F(1),F(0)),(yy,vy,F(0)),(zz,vz,typetap)]:
   rk,vr=reduce_rows([[q(x)for q in row]for row in mat])
   assert rk==3 and vr[3][3]==0
   assert [-vr[k][3]for k in range(3)]==[v,ty,F(0)]
  for x in rrts:
   assert x not in (F(0),F(1),F(2),F(a),yy)
   if not ye: assert x!=zz
   rk,vr=reduce_rows([[q(x)for q in row]for row in mat])
   assert rk==3 and vr[3][3]==0

  if not ye:continue
  xi=rts[1-ii]
  assert rr(xi)==0
  rk,mx=reduce_rows([[q(xi)for q in row]for row in mat]);assert rk==3
  vx,t8,t9=[-mx[k][3]for k in range(3)]
  assert vx==N(xi) and t9==0
  sq=[]
  for xp,vp in [(yy,vy),(zz,vz),(xi,vx)]:
   wp=w0(xp)+wv(xp)*vp
   sq.append([vp*R1q(xp)-3*xp*wp/2,vp*RU(xp)+(xp-2)*wp,vp*J(xp),vp*R0q(xp)-vp*vp])
  rk,mx=reduce_rows(sq+[[F(0)]*4]);assert rk==3
  kq,uq,lq=[-mx[k][3]for k in range(3)]
  assert [int(kq),int(uq),int(lq)]==[938,46,1113]
  rR=R0q+kq*R1q+uq*RU+lq*J;qq=-3*kq*X/2+uq*(X-2)
  aa0,rem=divmod(A[0],X*X*K);assert rem==0
  Rlin=F(a)*(-3*a*a+(2*a-5)*X+11*a-10)/(5*(3*a*a-15*a+20))
  den=aa0(1)*X+Rlin
  num=X*X*aa0+Rlin*N
  assert den.degree()==1 and den.gcd(num).degree()==0
  SQ=num*num-num*den*rR-qq*den*den*(w0+K*N)-qq*den*(wv-K)*num
  nSQ,rem=divmod(SQ,X*(X-1)*OO)
  assert rem==0 and SQ.degree()==8 and nSQ.degree()==4
  assert len(nSQ.roots())==4 and all(m==1 for x,m in nSQ.roots())
  assert [int(v)for v in nSQ.monic().coeffs()]==[234,697,501,1419,1]
  explore12()
print('Silent paired affine: two finite receiver branches; original tenth residual degree two and unit rank at both roots in every assignment.')
print('Silent paired affine origin-first: exact unit-rank square calibration at tenth and unit-led quartic at eleventh.')
assert count12==8
print('Silent paired affine origin-first: all eight original twelfth cases fail; collisions use the simple original-square derivative.')
