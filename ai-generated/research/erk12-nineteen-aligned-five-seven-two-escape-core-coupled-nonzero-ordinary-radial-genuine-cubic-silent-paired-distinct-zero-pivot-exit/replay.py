from pathlib import Path
from hashlib import sha256
from contextlib import redirect_stdout
from io import StringIO
from flint import fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
import runpy
f=Path(__file__).resolve().parent.parent/'erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-active-paired-complete'/'replay.py'
assert sha256((f.parent/'SHA256SUMS').read_bytes()).hexdigest()=='4e6dae8150c34f762ef7e674a26a51712757533f7d1b4b3267ba5c23cedaee13'
assert sha256(f.read_bytes()).hexdigest()=='fa40f18c9f9b0d4b2ef7664b74672ec81530e74eb0f877138f8f08e802e2895d'
with redirect_stdout(StringIO()):d=runpy.run_path(str(f))
setup=d['setup'];D=setup.__globals__

def study(p,t,swap):
 C=fmpz_mod_poly_ctx(p);x=C.gen()
 D.update(P=p,C=C,Z=C,X=x,zero=C(0))
 inv=lambda v:pow(int(v)%p,-1,p)
 D5=C([-1,20,-120,300,-330,132]);a,b=D5(2*t),D5(t)
 assert a!=0 and t%p!=0
 S=(7*int(a)+16*int(b))*inv(15*int(a))%p
 assert S==13 and (3*S*S-15*S+20)%p!=0
 J,W,L,Pv,AA,BB,R0,R1,Delta,E0,co=setup(S)
 assert any(b(1)!=0 for b in BB)
 m=inv(3)+(x-2)*(int(a)+4*int(b))*inv(3*int(a))-(x-1)*(x-2)
 P=-4*D5.compose(t*x)*inv(3*int(a))
 K=(x-2)*(x-S)
 N,rem=divmod(P-W(x,0),K);assert rem==0 and m+W(x,1)-W(x,0)==0
 Q,rem=divmod(N,x-1);assert rem==0 and Q.degree()==2
 F=fq_default_ctx(p,2,var='u');R=fq_default_poly_ctx(F);X=R.gen()
 lf=lambda P:R([F(int(P[i]))for i in range(P.degree()+1)])
 roots=lf(Q).roots()
 assert len(roots)==2 and all(k0==1 and a not in (F(0),F(1),F(2),F(S))for a,k0 in roots)
 y,z=[a for a,m0 in roots][::-1]if swap else [a for a,m0 in roots]
 assert all(any(lf(v)(a)!=0 for v in AA)for a in (y,z))
 JJ=lf(J);(JW,JV)=(lf(W(x,0)),lf(W(x,1)-W(x,0)))
 vals=[[lf(a0)(y)/JJ(y),-lf(a0)(z)/JJ(z),lf(b0)(z)/JJ(z)-lf(b0)(y)/JJ(y)]for a0,b0 in zip(AA[:2],BB[:2])]
 [R0a,R0b,R0c],[R1a,R1b,R1c]=vals
 D0=R0a*R1b-R1a*R0b;assert D0!=0
 vy,vz=D0/(R0c*R1b-R1c*R0b),D0/(R0a*R1c-R1a*R0c)
 wy,wz=JW(y)+JV(y)*vy,JW(z)+JV(z)*vz
 Wf=lambda x,v:JW(x)+JV(x)*v
 mf,Pf,Kf,Nf=map(lf,(m,P,K,N));assert wy==Pf(y)-mf(y)*vy and wz==Pf(z)-mf(z)*vz
 def beta(x,v):return [x,x*x,x**3,v,x**4+(x-1)*v/5]
 E=lambda i,x,v,w:(x**5,x*x*v,w)[i]-sum(F(int(a))*b for a,b in zip(co[i],beta(x,v)))
 dy,dz=[-5*h*JJ(h)for h in (y,z)]
 DD=[];HH=[];ells=[]
 for i in range(3):
  ell=(lf(AA[i])(y)+vy*lf(BB[i])(y))/(vy*JJ(y));ells.append(ell)
  assert ell*vz*JJ(z)==lf(AA[i])(z)+vz*lf(BB[i])(z)
  d,r=divmod(lf(BB[i])-ell*JJ,Kf);a,r0=divmod(lf(AA[i]),Kf);assert r==r0==0
  ZT=(X-z)/(y-z)*E(i,y,vy,wy)/dy+(X-y)/(z-y)*E(i,z,vz,wz)/dz-lf(L[i])
  DD.append(d);HH.append(-a-ZT*Nf)
 pad=(X-1)*(X-y)*(X-z)
 from itertools import combinations
 VQ=[]
 for i,j in combinations(range(3),2):
  q,r=divmod(DD[i]*HH[j]-DD[j]*HH[i],pad);assert r==0
  VQ.append(q)
 assert all(any(dd(u)!=0 for dd in DD)for u in (F(1),y,z))
 assert VQ[0].degree()==2
 R0,R1=lf(R0),lf(R1)
 from functools import reduce
 g=reduce(lambda a,b:a.gcd(b),VQ)
 assert g.degree()==2 and len(g.roots())==2
 rows_checked=0

 def det(M):
  from itertools import permutations
  return sum((-1)**sum(p[i]>p[j]for i in range(len(p))for j in range(i+1,len(p)))*reduce(lambda a,b:a*b,[M[i][p[i]]for i in range(len(p))])for p in permutations(range(len(M))))
 def invmat(M):
  n=len(M);m=[r[:]+[F(i==j)for j in range(n)]for i,r in enumerate(M)]
  for k in range(n):
   i=next((i for i in range(k,n)if m[i][k]!=0),None)
   if i is None:return None
   m[k],m[i]=m[i],m[k];v=m[k][k];m[k]=[u/v for u in m[k]]
   for i in range(n):
    if i!=k:
     s=m[i][k];m[i]=[u-s*v for u,v in zip(m[i],m[k])]
  return [r[n:]for r in m]
 def solve(M,b):
  iv=invmat(M)
  if iv is None:return None
  return [sum(u*v for u,v in zip(row,b))for row in iv]
 L=tuple(map(lf,L));AA=tuple(map(lf,AA));BB=tuple(map(lf,BB))
 Sf=F(S);f0=lambda x:x*x*(2-x);wh=lambda x:x*x*(x-1)*(3*x-7)/3
 Ru=-(Sf-2)*wh(Sf)/f0(Sf)*X*(X-1)*(X-2)/(Sf*(Sf-1)*(Sf-2))
 for xx,m0 in g.roots():
  assert m0==1 and xx not in (F(1),F(2),F(S),y,z)
  i=next(i for i,v in enumerate(DD)if v(xx)!=0)
  vx=HH[i](xx)/DD[i](xx);assert all(d(xx)*vx==h(xx)for d,h in zip(DD,HH))
  w=Pf(xx)-mf(xx)*vx
  I=Kf(xx)*Nf(xx)
  by=I*(xx-z)/((y-z)*dy);bz=I*(xx-y)/((z-y)*dz)
  assert w==Wf(xx,vx)+by*dy+bz*dz
  row=lambda x,v,w:[v*R1(x)-3*x*w/2,v*Ru(x)+(x-2)*w,v*JJ(x)]
  rhs=lambda x,v:v*v-v*R0(x)
  den=det([row(y,vy,wy),row(z,vz,wz),row(xx,vx,w)])
  assert den!=0
  k,u,l=solve([row(y,vy,wy),row(z,vz,wz),row(xx,vx,w)],[rhs(y,vy),rhs(z,vz),rhs(xx,vx)])
  sqR=R0+k*R1+u*Ru+l*JJ;sqq=-3*k*X/2+u*(X-2)
  assert k!=-4 and sqR(Sf)-sqq(Sf)*mf(Sf)-2*f0(Sf)!=0
  donors=[(y,vy,wy),(z,vz,wz),(xx,vx,w)]
  def Dlt(a):return -5*a*JJ(a)
  D11=[]
  for i in range(3):
   hc,rr=divmod(BB[i]-ells[i]*JJ,Kf);ac,rr0=divmod(AA[i],Kf);assert rr==rr0==0
   D11.append([hc,*[E(i,*a)-L[i]*Dlt(a[0])for a in donors],ac])
  D11.append([R(0),*[R(Dlt(x))for x,v,w in donors],-Nf])
  dn=det([r[:-1]for r in D11]);up=det([[-r[-1],*r[1:-1]]for r in D11])
  assert all(dn(v)!=0 for v in (F(1),y,z,xx))
  Sq=up**2-up*dn*sqR-sqq*dn*(Pf*dn-mf*up)
  old=(X-1)*(X-y)*(X-z)*(X-xx)
  so,rr=divmod(Sq,old);assert rr==0

  assert so.degree()==4
  assert so.gcd(dn).degree()==0 and so.gcd(old*Kf).degree()==0
  if len(so.roots())!=4: raise AssertionError(('not split',p,t,so.factor()))
  v7=sqR(Sf)-sqq(Sf)*mf(Sf)-f0(Sf);w7=Pf(Sf)-mf(Sf)*v7
  assert v7!=f0(Sf) and k!=-4
  base=[(F(1),F(1),F(0)),(F(2),F(-4),F(0)),(F(2),k,-(k+4)/3),
        (Sf,f0(Sf),wh(Sf)),(Sf,v7,w7)]
  BM=list(map(list,zip(*[beta(a,b)for a,b,c in base])))
  BI=invmat(BM);assert BI is not None
  def gam(a,b):return [(a*a-b)/2,(a**3-b)/3,(a**4+(a-2)*b)/4,(1-a)*b,(a**5+(a*a+a-3)*b)/5]
  def dot(a,b):return sum(x*y for x,y in zip(a,b))
  phi=lambda x:132*(t*x)**7/7-330*(t*x)**6/6+300*(t*x)**5/5-120*(t*x)**4/4+20*(t*x)**3/3-(t*x)**2/2
  for xi,mm in so.roots():
   assert mm==1 and dn(xi)!=0
   vl=up(xi)/dn(xi);wl=Pf(xi)-mf(xi)*vl
   oo=solve([[a(xi)for a in rr[:-1]]for rr in D11],[-rr[-1](xi)for rr in D11])
   assert oo is not None and oo[0]==vl
   tails=[Kf(xi)*a for a in oo[1:]]
   assert wl==Wf(xi,vl)+sum(a*Dlt(b[0])for a,b in zip(tails,donors))
   ds=donors+[(xi,vl,wl)]
   nds=base+ds; tapping=[[],[],[],[],[],[],[],[by,bz],tails]
   MP=[[vv*x**i for i in range(5)]+[ww*x**i for i in range(3)]+[phi(x)]for x,vv,ww in nds]
   MI=invmat(MP)
   assert MI is not None
   rows=[]
   for i in range(3):
    rows.append([BB[i]-ells[i]*JJ,*[R(E(i,*a))for a in ds],AA[i]-L[i]*Kf*Nf])
   rows.append([R(0),*[R(Dlt(a[0]))for a in ds],-Kf*Nf])
   for i,T in enumerate((lambda x,v,w:x**6,lambda x,v,w:x**3*v,lambda x,v,w:x*w)):
    fit=[dot([T(*a)for a in base],[BI[j][k]for j in range(5)])for k in range(5)]
    I=lambda x,v:dot(fit,gam(x,v));E1=lambda x,v,w:T(x,v,w)-dot(fit,beta(x,v))
    sig=lambda x:x**7/7 if i==0 else 0*x
    ar=[E1(*a)for a in ds]
    soT=[I(x,v)+dot(ar,tt)-sig(x)for (x,v,w),tt in zip(nds,tapping)]
    bc=[dot(r,soT)for r in MI]
    Pcal,Qcal=R(bc[:5]),R(bc[5:8]);lcal=bc[8]
    rows.append([I(X,F(1))-I(X,F(0))-Pcal+mf*Qcal,*[R(zz)for zz in ar],I(X,F(0))-sig(X)-Pf*Qcal-lcal*phi(X)])
   cut=(X-2)**2*(X-Sf)**2*(X-1)*(X-y)*(X-z)*(X-xx)*(X-xi)
   H12=det([r for i,r in enumerate(rows)if i!=4]);H12,rem=divmod(H12,cut);assert rem==0 and H12.degree()<=2
   sq12=[]
   for r in range(4,7):
    sr=rows[:4]+[rows[r]]
    dd=det([a[:-1]for a in sr]);nn=det([[-a[-1],*a[1:-1]]for a in sr])
    ssq=nn**2-nn*dd*sqR-sqq*dd*(Pf*dd-mf*nn)
    ssq,rem=divmod(ssq,cut);assert rem==0
    sq12.append(ssq)
   gs=reduce(lambda a,b:a.gcd(b),[H12]+sq12)
   def rank(M):
    return any(invmat(m) is not None for m in combinations(M,5))
   old_guard=[rank([[a(o)for a in row[:-1]]for row in rows])for o in (F(1),y,z,xx,xi)]
   assert H12.degree()==2 and gs.degree()==0 and all(old_guard)
   assert all(a.degree()==5 for a in sq12)
   rows_checked+=1
 return rows_checked

C31=fmpz_mod_poly_ctx(31);f20=C31(d['F20'].coeffs())
assert f20.degree()==20 and f20(5)==0 and f20.derivative()(5)!=0
counts=[study(31,5,swap)for swap in (False,True)]
assert counts==[8,8]
print('degree-20 place (31,5), S=13: two untapped late roots and two full-degree true tenth roots')
print('two orientations: 8 and 8 actual eleventh prefixes with unit inverses and quadratic twelfth / divided-square gcd 1')
print('no silent paired-six/seven distinct-eighth/ninth tableau with zero old marker pivot')
