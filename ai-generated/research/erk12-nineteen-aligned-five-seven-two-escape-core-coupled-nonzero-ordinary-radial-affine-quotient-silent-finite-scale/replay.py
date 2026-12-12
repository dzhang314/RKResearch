
from flint import fq_default_ctx,fq_default_poly_ctx
from itertools import permutations,combinations
from functools import reduce
def f(x):return x*x*(2-x)
def wh(x):return x*x*(x-1)*(3*x-7)/3
def W(x,V):return (-x**3*(3*x*x-15*x+20)+(14-3*x*x-3*x)*V)/12
def bb(x,v):return [x,x*x,x**3,v,x**4+(x-1)*v/5]
def gg(x,v):return [(x*x-v)/2,(x**3-v)/3,(x**4+(x-2)*v)/4,(1-x)*v,(x**5+v*(x*x+x-3))/5]
dot=lambda a,b:sum((x*y for x,y in zip(a,b)),zero)
def old(S,L):
 a1=F(1);a2=F(2);n=F(-4)
 nodes=[(a1,a1),(a2,n),(a2,F(0)),(S,f(S)),(L,f(L))]
 ww=[F(0),F(0),-F(4)/3,wh(S),wh(L)]
 V=[bb(*r) for r in nodes]
 M=[[a[i] for a in V]+[F(i==j)for j in range(5)]for i in range(5)]
 for i in range(5):
  k=next(k for k in range(i,5)if M[k][i]!=0); M[i],M[k]=M[k],M[i]
  us=M[i][i]; M[i]=[a/us for a in M[i]]
  for k in range(5):
   if k!=i:M[k]=[a-M[k][i]*b for a,b in zip(M[k],M[i])]
 M=[r[5:]for r in M]
 fit=lambda L:[sum((L[i]*M[i][j]for i in range(5)),F(0))for j in range(5)]
 drv=fit([(a-1)*b for a,b in nodes])
 assert dot(drv,gg(X,X))==W(X,X) and dot(drv,gg(X,X**2))==W(X,X**2)
 Dt=lambda x,v:(x-1)*v-dot(drv,bb(x,v))
 L0=[F(-1),F(3),F(0)]
 tt=[lambda x,v:x**5,lambda x,v:x*x*v,W]
 ss=[lambda x:x**6/6,lambda x:0*x,lambda x:0*x]
 Fs=[fit([a**5 for a,b in nodes]),fit([a*a*b for a,b in nodes]),fit(ww)]
 nodes=[nodes[i] for i in (0,1,3,4)];ww=[ww[i] for i in (0,1,3,4)]
 def interp(xs,ys):
  y=zero
  for a,b in zip(xs,ys):
   z=Z(b)
   for u in xs:
    if u!=a:z=z*(X-u)/(a-u)
   y+=z
  return y
 a,b,c=(X for i in range(3))
 Gs=interp([a for a,v in nodes],[(a-2)*w/v for (a,v),w in zip(nodes,ww)])
 K0=(X-2)*W(X,F(0));K1=(X-2)*(W(X,F(1))-W(X,F(0)))-Gs
 AA=[]; BB=[]; EE=[]; FF=[]
 for i in range(3):
  fi=Fs[i]
  PL=interp([a for a,v in nodes],[(dot(fi,gg(a,v))[0]-ss[i](a)-L0[i]*w)/v for (a,v),w in zip(nodes,ww)])
  base=lambda v:dot(fi,gg(X,v))-ss[i](X)-L0[i]*W(X,v)-v*PL
  fbase=lambda v:tt[i](X,v)-dot(fi,bb(X,v))-L0[i]*Dt(X,v)
  A=base(F(0));B=base(F(1))-A;E=fbase(F(0));G=fbase(F(1))-E
  AA.append(A);BB.append(B);EE.append(E);FF.append(G)
 e=EE[0]+f(X)*FF[0]
 assert e==X*(X-1)*(X-2)*(X-S)*(X-L)
 assert EE[1]+f(X)*FF[1]==-e and EE[2]+f(X)*FF[2]==0
 assert EE[0](0)+EE[1](0)==0 and FF[0](0)+FF[1](0)==2
 return K0,K1,AA,BB,EE,FF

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

def det(m):
 return sum(((-1)**sum(p[i]>p[j]for i in range(len(p))for j in range(i+1,len(p))) *
  reduce(lambda a,b:a*b,(m[i][j]for i,j in enumerate(p)),Z(1))
             for p in permutations(range(len(m)))),zero)

def solrows(A,x,idx):
 rows=[A[i]for i in idx]; n=len(rows)
 return solveMat([[u(x)for u in row[:n]]for row in rows],[-row[n](x)for row in rows])
def params(p,t0,extension,oldsplit=True):
 global F,Z,X,zero
 F=fq_default_ctx(p,extension,var='u')
 Z=fq_default_poly_ctx(F);X=Z.gen();zero=Z(0)
 t=F(t0)
 d5=lambda x:132*x**5-330*x**4+300*x**3-120*x*x+20*x-1
 A=d5(2*t);B=d5(t)
 if A==0:return []
 rho=(16*B-5*A)/(3*A)
 D=-3*(X-rho)
 P=-4*d5(t*X)/(3*A)
 m=F(1)/3+(A+4*B)*(X-2)/(3*A)
 N,rm=divmod(12*P+X**3*(3*X**2-15*X+20),X-2);assert rm==0
 if N(rho)==0:return []
 H,rm=divmod(N-f(X)*D,X-1);assert rm==0
 if H.degree()!=3:return []
 R=[r for r,k in H.roots() if k==1]
 if len(R)!=3 or any(r in (0,1,2,rho) for r in R):return []
 Qentry=[]
 for rr in R:
  S,L=[r for r in R if r!=rr]
  e=S+L;j=S*L;xi=(e-2)/j
  gamma=20-8*e+3*j
  a=-2112*t**5/A
  alpha=12*rho-gamma*a-12*(2+rr)
  beta=gamma*a*rr+24*rr
  denom=alpha+xi*beta
  if denom==0:return []
  pi=rr*(beta+2*alpha)/denom
  su=2+xi*pi
  Yq=X*X-su*X+pi
  yroots=[r for r,n in Yq.roots()if n==1]
  if len(yroots)!=2 or any(r in (0,1,2,rho,S,L,rr) for r in yroots):return []
  y,z=yroots
  vy=N(y)/D(y);vz=N(z)/D(z)
  if vy==f(y) or vz==f(z):return []
  K0,K1,AA,BB,EE,FF=old(S,L)
  ky=K0(y)+K1(y)*vy;kz=K0(z)+K1(z)*vz
  if ky==0 or kz==0:return []
  ell=[(a(y)+b(y)*vy)/ky for a,b in zip(AA,BB)]
  assert all(a(z)+b(z)*vz==kz*l for a,b,l in zip(AA,BB,ell))
  dt=lambda x,v:5*(x-2)*(v-f(x))/4
  d8=dt(y,vy);d9=dt(z,vz)
  mat=[]
  for i,l in enumerate(ell):
   ey=EE[i](y)+FF[i](y)*vy-(X-2)*l*d8
   ez=EE[i](z)+FF[i](z)*vz-(X-2)*l*d9
   mat.append([BB[i]-l*K1,ey,ez,AA[i]-l*K0])
  mat.append([(X-2)*D,Z(12*d8),Z(12*d9),-(X-2)*N])
  U10=det(mat); cut=(X-1)*(X-2)**2*(X-S)*(X-L)*(X-y)*(X-z)
  rem,rm=divmod(U10,cut);assert rm==0
  if rem.degree()!=2:return []
  x10=[r for r,n in rem.roots() if n==1]
  if len(x10)!=2 or any(r in (0,1,2,S,L,y,z) for r in x10):return []
  if not all(solrows(mat,r,(0,1,3)) is not None for r in (F(1),S,L,y,z,*x10)):return []
  rr0=[rr,S,L,y,z,*x10]
  Qentry.append(rr0)
 return Qentry
def audit(p,t0,extension):
 global F,Z,X,zero
 entries=params(p,t0,extension)
 assert len(entries)==3
 t=F(t0); f=lambda x:x*x*(2-x);wh=lambda x:x*x*(x-1)*(3*x-7)/3
 d5=lambda x:132*x**5-330*x**4+300*x**3-120*x*x+20*x-1
 A=d5(2*t);B=d5(t);rho=(16*B-5*A)/(3*A);D=-3*(X-rho)
 P=-4*d5(t*X)/(3*A);m=F(1)/3+(A+4*B)*(X-2)/(3*A)
 N,rem=divmod(12*P+X**3*(3*X**2-15*X+20),X-2);assert rem==0
 fails=[];num12=0;n10=0
 def phi(x):
  tx=t*x
  return 132*tx**7/7-330*tx**6/6+300*tx**5/5-120*tx**4/4+20*tx**3/3-tx**2/2
 def interp(xs,ys):
  out=zero
  for a,b in zip(xs,ys):
   z=Z(b)
   for u in xs:
    if u!=a:z=z*(X-u)/(a-u)
   out+=z
  return out
 for rr,S0,L0,y0,z0,x0,x1 in entries:
  for S,L in ((S0,L0),(L0,S0)):
   for y,z in ((y0,z0),(z0,y0)):
    K0,K1,AA,BB,EE,FF=old(S,L)
    vy,vz=N(y)/D(y),N(z)/D(z)
    wy,wz=W(y,vy),W(z,vz)
    W0=W(X,F(0));Wv=W(X,F(1))-W0
    delta=lambda x,v:5*(x-2)*(v-f(x))/4
    ell=[(a(y)+b(y)*vy)/(K0(y)+K1(y)*vy)for a,b in zip(AA,BB)]
    def ec(i,z,v,w):
     return EE[i](z)+FF[i](z)*v+int(i==2)*(w-W(z,v))-(X-2)*ell[i]*delta(z,v)
    lay=[F(1),F(2),S,L]
    R0=interp(lay,[F(1),F(-4),f(S),f(L)])
    R1=interp(lay,[F(0),F(0),3*S*wh(S)/(2*f(S)),3*L*wh(L)/(2*f(L))])
    Ru=interp(lay,[F(0),F(0),-(S-2)*wh(S)/f(S),-(L-2)*wh(L)/f(L)])
    row=lambda x,v,w:[v*R1(x)-3*x*w/2,v*Ru(x)+(x-2)*w]
    out=solveMat([row(y,vy,wy),row(z,vz,wz)],[vy*vy-vy*R0(y),vz*vz-vz*R0(z)])
    assert out is not None
    k,u=out;R3=R0+k*R1+u*Ru;q=-3*k*X/2+u*(X-2)
    assert k!=-4
    mat=[]
    for i,l in enumerate(ell):mat.append([BB[i]-l*K1,ec(i,y,vy,wy),ec(i,z,vz,wz),AA[i]-l*K0])
    mat.append([(X-2)*D,Z(12*delta(y,vy)),Z(12*delta(z,vz)),-(X-2)*N])
    base=[(F(1),F(1),F(0)),(F(2),F(-4),F(0)),(F(2),k,-(k+4)/3),(S,f(S),wh(S)),(L,f(L),wh(L))]
    M=[[b[i]for b in [betaA(x,v)for x,v,w in base]]for i in range(5)]
    IM=inverse(M);assert IM is not None
    def fit(fun):
     vals=[fun(x,v,w)for x,v,w in base]
     return [sum((vals[i]*IM[i][j]for i in range(5)),F(0))for j in range(5)]

    U10=det(mat);cut=(X-1)*(X-2)**2*(X-S)*(X-L)*(X-y)*(X-z)
    resid,err=divmod(U10,cut);assert U10.degree()==9 and resid.degree()==2 and err==0
    ii=[mat[j]for j in (0,1,3)]
    den=det([a[:3]for a in ii]);num=det([[-a[3],*a[1:3]]for a in ii])
    assert all(den(a)!=0 for a in (F(1),S,L,y,z))
    sq=num*num-num*den*R3-q*den*(P*den-m*num)
    assert sq.gcd(resid).degree()==0
    num12+=1

 assert num12==12
 print('Silent affine distinct later clocks: all twelve components at (181,25) give nonzero actual stage-ten square resultants.')
audit(181,25,1)
