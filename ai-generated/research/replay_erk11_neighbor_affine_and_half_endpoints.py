#!/usr/bin/env python3
"""Exact original-left quartic guard replay; requires python-flint 0.9.0."""
from itertools import combinations
import flint
F=flint.fmpq
P=flint.fmpq_poly
C=flint.fmpq_mpoly_ctx.get(('a','b','s'))
a,b,s=C.gens()
zero=C.from_dict({})
one=C.from_dict({(0,0,0):1})
d=1-b; Y=1-s
W=s*s*(s-a)**2
V=(1-s)**2*(s-d)**2
N=[[3,-32,108,-144,66],[-32,388,-1404,1956,-924],[108,-1404,5316,-7644,3696],
   [-144,1956,-7644,11256,-5544],[66,-924,3696,-5544,2772]]
def dot(l,r):return 210*sum((l[i]*N[i][j]*r[j] for i in range(5) for j in range(5)),zero)
def prim(f):return C.from_dict({(i,j,k+1):c/(k+1) for (i,j,k),c in f.to_dict().items()})
def it(f,shift=0):
 o={}
 for (i,j,k),c in f.to_dict().items():o[(i,j,0)]=o.get((i,j,0),0)+c/(k+shift+1)
 return C.from_dict(o)
def L(t):return [t**(j+1) for j in range(5)]
def R(t):return [(1-t)*t**j for j in range(5)]
def qdiv(p,g):
 q,r=divmod(p,g)
 assert r.is_zero()
 return q
C2d=flint.fmpq_mpoly_ctx.get(('a','b'))
aa,bb=C2d.gens()
one0=C2d.from_dict({(0,0):1})
zero0=C2d.from_dict({})
def dcol(f,k=0):
 return C2d.from_dict({(i,j):v for (i,j,h),v in f.to_dict().items() if h==k})
def fs(poly,u,v,n):
 return sum((dcol(poly,i)*u**i*v**(n-i) for i in range(n+1)),zero0)
def dv(f):
 if f.degrees()[1]!=0:print(f.degrees());assert False
 a0=f.to_dict()
 return P([a0.get((i,0),0) for i in range(f.degrees()[0]+1)])
def rowdot(L,R):return 210*sum((L[i]*N[i][j]*R[j] for i in range(5) for j in range(5)),zero0)
def gcdgeo(f,known):
 for t in known:
  while True:
   h=f.gcd(t)
   if h.total_degree()==0:break
   f=f//h
 return f
def form():
  p=prim(W);q=it(V)-prim(V)
  H=it(p*V); C1=it(p*V,1);C2=it(W*q,1);J=it(p*q)
  I0,I1,I2=[it(W*V,k) for k in range(3)]
  zd=H*I1-C2*I0
  zn=H*I2-C2*I1
  U=C1*zd-H*zn
  S=C2*zd-H*zn
  one=C.from_dict({(0,0,0):1})
  dl=[one,zero,zero,zero,zero];da=[(i+1)*a**i for i in range(5)]
  r1=[one]*5;rd=[d**j-((1-d)*j*d**(j-1) if j else zero) for j in range(5)]
  def dto(l,r):return sum((l[i]*N[i][j]*r[j] for i in range(5) for j in range(5)),zero)
  k00=dto(dl,r1);assert k00==one
  K10=dto(da,r1)
  phi=[u-K10*v for u,v in zip(da,dl)]
  detK=dto(phi,rd)
  g=dto(phi,R(s))
  atd=g.compose(a,b,d)
  hr=qdiv(b**5*g-30*atd*q,(1-s)**2)
  gr=qdiv(hr,s-d)
  gAtd=gr.compose(a,b,d)
  hh=qdiv(gr-gAtd,s-d)
  assert hh.degrees()[2]<=1
  h0,h1=[dcol(hh,k) for k in range(2)]
  Z=dcol(zd)*h0+dcol(zn)*h1
  Aux=30*dcol(atd)*dcol(J*zd)+h1*dcol(U)
  poly=[dcol(detK),Z,Aux]
  names=['a','b','a-d','H','J','zD','U','s-z','s-1','s-0','s-a','s-d','z-a','z-d']
  guards=list(map(dcol,[a,b,a-d,H,J,zd,U,S,H-C2,C2,C2-a*H,C2-d*H,zn-a*zd,zn-d*zd]))
  return poly,guards,names

qp=flint.fmpq_poly

def monic(f):
    return f/f[f.degree()]

def number_field(F):
    F=monic(F)
    qone=qp([1])
    qzero=qp()
    def trim(xs):
        while xs and xs[-1].is_zero():
            xs.pop()
        return xs
    def inv(x):
        r,s=F,x
        y,z=qzero,qone
        while not s.is_zero():
            h,v=divmod(r,s)
            r,s=s,v
            y,z=z,(y-h*z)%F
        assert r.degree()==0 and r[0]!=0
        return (y/r[0])%F
    def rem(f,g):
        out=f[:]
        i=inv(g[-1])
        while len(out)>=len(g):
            shift=len(out)-len(g)
            c=(out.pop()*i)%F
            for j in range(len(g)-1):
                out[shift+j]=(out[shift+j]-c*g[j])%F
            trim(out)
        return out
    def gcd(f,g):
        while g:
            f,g=g,rem(f,g)
        assert f
        c=inv(f[-1])
        return [(x*c)%F for x in f]
    def from_biv(f):
        c=f.to_dict()
        na,nd=f.degrees()
        return trim([qp([c.get((i,j),0) for i in range(na+1)])%F for j in range(nd+1)])
    def at_biv(f,v):
        z=qzero
        for u in reversed(from_biv(f)):
            z=(z*v+u)%F
        return z
    return from_biv,at_biv,gcd

def setup(C,a,b):
 x=C.gen();y=1-x;zero=C([0])[0];one=C([1])[0];d=1-b
 w=x*x*(x-a)**2;V=y*y*(x-d)**2
 def int_(r,k=0):return sum((r[i]/(i+k+1) for i in range(len(r))),zero)
 def primitive(p):return C([zero]+[p[i]/(i+1) for i in range(len(p))])
 P=primitive(w);Q=int_(V)-primitive(V)
 H=int_(P*V);C1=int_(P*V,1);C2=int_(w*Q,1);J=int_(P*Q)
 I0,I1,I2=[int_(w*V,i) for i in range(3)]
 s=C2/H;z=(I2-s*I1)/(I1-s*I0)
 A=s*(s-a);B=(1-s)*(s-d)
 vv=J*B*(s-z)/(C1-z*H)
 L0=[(s**(i+1)-P(s)/P(a)*a**(i+1))/A for i in range(5)]
 L1=[a**(i+1)/P(a) for i in range(5)]
 R0=[((1-s)*s**i-Q(s)/Q(d)*(1-d)*d**i)/B+vv*(1-d)*d**i/Q(d) for i in range(5)]
 D0=[one,zero,zero,zero,zero];Da=[(i+1)*a**i for i in range(5)]
 E0=[one]*5;Ed=[d**i-((1-d)*i*d**(i-1) if i else zero) for i in range(5)]
 def dt(l,r):return sum((l[i]*N[i][j]*r[j] for i in range(5) for j in range(5)),zero)
 S=[(dt(l,e0),dt(l,e1)) for l in (L0,L1) for e0,e1 in [(E0,Ed)]]
 K=[(dt(l,E0),dt(l,Ed)) for l in (D0,Da)]
 return (a,b,d,s,z,vv,J,L0,L1,R0,D0,Da,E0,Ed,S,K,H,I0,I1,I2),dt
def det3(A):
 x,y,z=A
 return x[0]*(y[1]*z[2]-y[2]*z[1])-x[1]*(y[0]*z[2]-y[2]*z[0])+x[2]*(y[0]*z[1]-y[1]*z[0])

def residue(p,a0,b0):
    C=flint.fmpz_mod_poly_ctx(p)
    r=lambda q:int(q.numerator)*pow(int(q.denominator),-1,p)%p
    a=C([a0])[0]
    b=C([b0])[0]
    z=C([0])[0]
    def ev(f):
        return sum((r(c)*a**i*b**j for (i,j),c in f.to_dict().items()),z)
    def spec(f):
        v=[z]*(f.degrees()[1]+1)
        for (i,j),c in f.to_dict().items():v[j]+=r(c)*a**i
        return C(v)
    return C,a,b,r,ev,spec

def measure(C,a,b):
    data,dot=setup(C,a,b)
    a,b,d,s,z,v,J,L0,L1,R0,D0,Da,E0,Ed,*_=data
    beta=210*dot(L1,R0)-v/J
    assert beta!=0
    u=-210*dot(L0,R0)/beta
    assert u!=0
    L=[r+u*t for r,t in zip(L0,L1)]
    return (data,dot,beta,u,L)

def full_fit(C,w,c,x0,sc,vr,side,J,v,u,D0,Da,E0,Ed,f):
   if side:
     l0,l1=f(D0,vr),f(Da,vr)
   else:
     l0,l1=f(vr,E0),f(vr,Ed)
   if l0==0:return ('slope',)
   X=C.gen();Y=1-X;z=C([0])[0]
   if side:
      es=C([0]+[sum((N[i][j]*vr[j] for j in range(5)),z) for i in range(5)])
   else:
      es=sum((sum((vr[i]*N[i][j] for i in range(5)),z)*X*Y**j for j in range(5)),C([]))
   h=w/2;phi=X*X*(w-X)
   B0=X*(X-w)*(X-h);B1=(X-h)*(w*l0-(l0-l1)*X)
   E,R=divmod(w**5*es-X**3*(6*X**2-15*w*X+10*w*w)*es(w),X*(X-w));assert R.is_zero()
   S0=-w*E[0]*(X-w)*(X-h)
   S1,R=divmod(w*(E*B1(0)-E[0]*B1),X);assert R.is_zero()
   Cc=[phi,X*B0,X*B1,B0,B1]
   wt=X*Y*(X-w)*(X-c)
   def it(p,j):return sum((p[i]/(i+j+1) for i in range(len(p))),z)
   rho=J/(u*v)
   M=[[it(wt*p,j)-rho*sc**j*p(sc) for p in Cc] for j in range(3)]
   det=det3([v[:3] for v in M])
   vv=[[-det3([[r[k] if k!=i else r[j] for k in range(3)] for r in M]) for i in range(3)]
       for j in (3,4)]
   Oo=[w*x0*(x0-w)*E[0],x0*S0(x0),x0*S1(x0),S0(x0),S1(x0)]
   g0,g1=[sum((u*v for u,v in zip(col,Oo[:3])),z)+det*Oo[3+i] for i,col in enumerate(vv)]
   if g1==0:return ('affine',)
   t=-g0/g1
   if t==0:return ('t=0',)
   js=None
   for jj in combinations(range(4),3):
       rows=[(M+[Oo])[i] for i in jj]
       deti=det3([r[:3] for r in rows])
       if deti!=0:
           js=jj
           break
   if js is None:return ('rank',)
   U,W,T=[-det3([[r[k] if k!=i else r[3]+t*r[4] for k in range(3)] for r in rows])/deti for i in range(3)]
   assert all(r[0]*U+r[1]*W+r[2]*T+r[3]+t*r[4]==0 for r in M+[Oo])
   P=w*(U+(X-h)*(T-t*W)/t)
   Q=U*phi+W*X*B0+T*X*B1+B0+t*B1
   return 'fit',P,Q,t,(l0,l1,det,g0,g1),js

def place(F,K,Q,guards,p,a0,b0):
    C,a,b,red,evalw,spec=residue(p,a0,b0)
    h=C([red(c) for c in monic(F).coeffs()])
    assert h.degree()==F.degree() and h(a)==0 and h.derivative()(a)!=0
    kk=spec(K)
    assert kk.degree()==3
    g=kk.gcd(spec(Q))
    assert g.degree()==1 and -g[0]/g[1]==b
    assert all(evalw(w)!=0 for w in guards)
    return C,a,b

def det4(M):
  O=M[3]
  return sum(((-1)**(3+j)*O[j]*det3([[row[k] for k in range(4) if k!=j] for row in M[:3]]) for j in range(4)),zero)
def toC(f):return C.from_dict({(i,j,0):t for (i,j),t in f.to_dict().items()})
def width_rows():
 p=prim(W);q=it(V)-prim(V)
 H=it(p*V);C1=it(p*V,1);C2=it(W*q,1);J=it(p*q)
 I0,I1,I2=[it(W*V,k) for k in range(3)]
 Hd,Cl,Cr,Jd,I0d,I1d,I2d=map(dcol,(H,C1,C2,J,I0,I1,I2))
 zD=Hd*I1d-Cr*I0d;zN=Hd*I2d-Cr*I1d
 U=Cl*zD-Hd*zN;S=Cr*zD-Hd*zN
 BN=(Hd-Cr)*(Cr-(1-bb)*Hd)
 Rhat=[U*fs(qdiv(b**5*f-30*q*g,(1-s)*(s-d)),Cr,Hd,3)+30*Jd*BN*S*dcol(g) for f,g in zip(R(s),R(d))]
 Lhat=[fs(qdiv(a**5*f-30*p*g,s*(s-a)),Cr,Hd,3) for f,g in zip(L(s),L(a))]
 la=[dcol(g) for g in L(a)]
 beta=30*rowdot(la,Rhat)-aa**5*bb**5*BN*S
 alpha=rowdot(Lhat,Rhat)
 L9=[beta*v-30*alpha*w for v,w in zip(Lhat,la)]
 Rs,guards,_=form()
 K=gcdgeo(Rs[0],guards)
 return p,q,Hd,Cl,Cr,U,S,BN,Rhat,L9,alpha,beta,K,guards+[BN,alpha,beta],zD,zN
def A_polys(R):
    ngh=R.degrees()[1]
    tab=[{} for _ in range(ngh+1)]
    for (i,j),c in R.to_dict().items():tab[j][i]=c
    return [qp([row.get(i,0) for i in range(max(row,default=-1)+1)]) for row in tab]

def compact_spec(f,p,a):
    xs=A_polys(f)
    r=lambda q:int(q.numerator)*pow(int(q.denominator),-1,p)%p
    C=flint.fmpz_mod_poly_ctx(p)
    return C([C([r(c) for c in f.coeffs()])(a) for f in xs])

def raw_masks(side):
    p,q,Hd,Cl,Cr,U,S,BN,Rhat,L9,alpha,beta,K,guards,zD,zN=width_rows()
    dl=[one0,zero0,zero0,zero0,zero0];da=[(i+1)*aa**i for i in range(5)]
    L0,L1=rowdot(dl,Rhat),rowdot(da,Rhat)
    gl0=L0.gcd(L1)
    L0,L1=L0//gl0,L1//gl0
    actual=[L0*u-L1*v for u,v in zip(da,dl)]
    gL=actual[0]
    for v in actual[1:]:gL=gL.gcd(v)
    actual=[v//gL for v in actual]
    if side:
        w,c,ns,ds=a,d,Cr,Hd
        hull0,hull1=map(toC,(L0,L1))
        e=sum((toC(Rhat[j])*N[i][j]*s**(i+1) for i in range(5) for j in range(5)),zero)
        xx,xd=Cr,Hd
    else:
        w,c,ns,ds=b,1-a,Hd-Cr,Hd
        Ed=[dcol(d**i-((1-d)*i*d**(i-1) if i else zero)) for i in range(5)]
        rs0,rs1=rowdot(actual,[one0]*5),rowdot(actual,Ed)
        gt=rs0.gcd(rs1)
        hull0,hull1=map(toC,(rs0//gt,rs1//gt))
        e=sum((toC(actual[i])*N[i][j]*s*(1-s)**j for i in range(5) for j in range(5)),zero)
        xx,xd=zD-zN,zD
    h=w/2
    P=prim(s*s*(s-w)**2)
    E=qdiv(w**5*e-30*P*e.compose(a,b,w),s*(s-w))
    E0=toC(dcol(E))
    B0=s*(s-w)*(s-h)
    B1=(s-h)*(w*hull0-(hull0-hull1)*s)
    S0=-w*E0*(s-w)*(s-h)
    S1=qdiv(w*(E*toC(dcol(B1))-E0*B1),s)
    cols=[s**2*(w-s),s*B0,s*B1,B0,B1]
    O=[w*s*(s-w)*E0,s*S0,s*S1,S0,S1]
    O=[fs(v,xx,xd,3) for v in O]
    wt=s*(1-s)*(s-w)*(s-c)
    M=[[it(wt*g,j) for g in cols] for j in range(3)]
    def dt(columns):
        Mj=[[r[k] for k in columns] for r in M]
        base=dcol(det3(Mj))
        evals=[cols[k] for k in columns]
        adj=sum((s**j*det3([row if i!=j else evals for i,row in enumerate(Mj)]) for j in range(3)),zero)
        assert adj.degrees()[2]<=6
        return alpha*BN*S*base+U*beta*fs(adj,ns,ds,6)
    D=dt([0,1,2])
    c0,c1=[[ -dt([i if k==j else k for k in range(3)]) for j in range(3)] for i in (3,4)]
    live=guards+[K,L0,L1]+([] if side else [rs0,rs1])
    # A common factor in the whole outer row is live even when the raw affine pivot vanishes.
    go=O[0]
    for z in O[1:]:go=go.gcd(z)
    O=[r//go for r in O]
    g0,g1=[D*O[3+i]+sum((u*v for u,v in zip(cc,O[:3])),zero0) for i,cc in enumerate([c0,c1])]
    return K,live,D,g0,g1

def mat(C,w,c,x0,sc,vr,side,J,v,u,D0,Da,E0,Ed,f):
   if side:
     l0,l1=f(D0,vr),f(Da,vr)
   else:
     l0,l1=f(vr,E0),f(vr,Ed)
   if l0==0 or l1==0:return None
   X=C.gen();Y=1-X;z=C([0])[0]
   if side:
      es=C([0]+[sum((N[i][j]*vr[j] for j in range(5)),z) for i in range(5)])
   else:
      es=sum((sum((vr[i]*N[i][j] for i in range(5)),z)*X*Y**j for j in range(5)),C([]))
   h=w/2;phi=X*X*(w-X)
   B0=X*(X-w)*(X-h);B1=(X-h)*(w*l0-(l0-l1)*X)
   E,R=divmod(w**5*es-X**3*(6*X**2-15*w*X+10*w*w)*es(w),X*(X-w));assert R.is_zero()
   S0=-w*E[0]*(X-w)*(X-h)
   S1,R=divmod(w*(E*B1(0)-E[0]*B1),X);assert R.is_zero()
   Cc=[phi,X*B0,X*B1,B0,B1]
   wt=X*Y*(X-w)*(X-c)
   def it(p,j):return sum((p[i]/(i+j+1) for i in range(len(p))),z)
   rho=J/(u*v)
   M=[[it(wt*p,j)-rho*sc**j*p(sc) for p in Cc] for j in range(3)]
   return M+[ [w*x0*(x0-w)*E[0],x0*S0(x0),x0*S1(x0),S0(x0),S1(x0)] ],Cc,(l0,l1)

def cofactors(C,A):
  z=C([0])[0]
  def d4(rows):
    return sum((v*(-1)**j*det3([r[:j]+r[j+1:] for r in rows[1:]]) for j,v in enumerate(rows[0])),z)
  return [(-1)**i*d4([r[:i]+r[i+1:] for r in A]) for i in range(5)]

def inv_shape(C,w,l,Qt):
  X=C.gen();h=w/2
  l0,l1=l
  L=w*l0-(l0-l1)*X
  phi=X*X*(w-X)
  Uf=Qt(h)/phi(h)
  G,rem=divmod(Qt-Uf*phi,X-h);assert rem.is_zero()
  Bf=G[0]/L[0]
  Tf=(G(w)/L(w)-Bf)/w
  Cq,r=divmod(G-(Tf*X+Bf)*L,X*(X-w));assert r.is_zero()
  Af,Wf=Cq[0],Cq[1]
  assert Cq.degree()<=1
  return Uf,Wf,Tf,Af,Bf

def interpret(C,w,c):
  Uf,Wf,Tf,Af,Bf=c
  if Af==0 or Bf==0:return None
  t=Bf/Af
  P=w*(Uf+(C.gen()-w/2)*(Tf/t-Wf))
  if P.is_zero():return None
  return t,P

def site(C,a,b,opp):
  data,dp,beta,u,L9=measure(C,a,b)
  a,b,d,s,z,v,J,_,_,R9,D0,Da,E0,Ed,*_=data
  l0,l1=dp(D0,R9),dp(Da,R9)
  L7=[l0*q-l1*p for p,q in zip(D0,Da)]
  l=mat(C,a,d,s,s,R9,True,J,v,u,D0,Da,E0,Ed,dp)
  r=mat(C,b,1-a,1-z,1-s,L7,False,J,v,u,D0,Da,E0,Ed,dp)
  if l is None or r is None:return None
  ls,rs=map(lambda q:cofactors(C,q[0]),[l,r])
  X=C.gen();z=C([0])[0]
  if opp==0:
    if all(t==0 for t in ls):return None
    Q=sum((c*p for c,p in zip(ls,l[1])),C([]))
  else:
    if all(t==0 for t in rs):return None
    Q=sum((c*p(1-X) for c,p in zip(rs,r[1])),C([]))
  if Q(0)==0 or Q(1)==0:return None
  U,V=inv_shape(C,a,l[2],Q),inv_shape(C,b,r[2],Q(1-X))
  # Rank-free raw temporal check in the opposite orientation.
  Ol=sum((c*p for c,p in zip(U,l[0][-1])),z)
  Or=sum((c*p for c,p in zip(V,r[0][-1])),z)
  L,R=interpret(C,a,U),interpret(C,b,V)
  if L is None or R is None:return None
  tl,p=L;tr,q=R
  mark=p[0]*q[1]+p[1]*(q[0]+q[1])
  if not any(j!=0 for j in [Ol,Or,mark]):return None
  def ints(v):return list(map(int,v))
  return [ints(ls),ints(rs),ints(Q.coeffs()),ints(p.coeffs()),ints(q.coeffs()),ints([tl,tr,Ol,Or,mark])]

def laws():
    p,q,Hd,Cl,Cr,U,S,BN,Rhat,L9,alpha,beta,K,guards,zD,zN=width_rows()
    ld=[one0,zero0,zero0,zero0,zero0];la=[(i+1)*aa**i for i in range(5)]
    ll0,ll1=rowdot(ld,Rhat),rowdot(la,Rhat)
    gg=ll0.gcd(ll1);ll0,ll1=ll0//gg,ll1//gg
    L7=[ll0*x-ll1*y for x,y in zip(la,ld)]
    G=L7[0]
    for x in L7[1:]:G=G.gcd(x)
    L7=[x//G for x in L7]
    rrD=[dcol(d**i-((1-d)*i*d**(i-1) if i else zero)) for i in range(5)]
    rr0,rr1=rowdot(L7,[one0]*5),rowdot(L7,rrD)
    def eL():
        return sum((toC(Rhat[j])*N[i][j]*s**(i+1) for i in range(5) for j in range(5)),zero)
    def eR(L):
        return sum((toC(L[i])*N[i][j]*s*(1-s)**j for i in range(5) for j in range(5)),zero)
    el=eL()
    er0=eR(L9)
    er=eR(L7)
    ql=qdiv(el-el.compose(a,b,a),s-a)
    qr=qdiv(er0-er0.compose(a,b,b),s-b)
    def primitive(w,e):
       P=prim(s**2*(s-w)**2)
       return qdiv(w**5*e-30*P*e.compose(a,b,w),s*(s-w))
    def slope(e,w):
       f=e.derivative(2)
       return toC(dcol(f)),f.compose(a,b,w)
    def jt(w,E,QL,l0,l1):
       ql0=toC(dcol(QL));qla=QL.compose(a,b,w)
       return qdiv(E*((w-s)*l1*ql0-s*l0*qla)-w*l1*toC(dcol(E))*QL,s)
    JL=jt(a,primitive(a,el),qr.compose(a,b,1-s),*slope(el,a))
    JR=jt(b,primitive(b,er),ql.compose(a,b,1-s),*slope(er,b))
    assert JL.degrees()[2]<=3 and JR.degrees()[2]<=3
    G=guards+[K,ll0,ll1,rr0,rr1]
    out=[fs(p,aa0,bb0,3) for p,aa0,bb0 in [(JR,zD-zN,zD),(JL,Cr,Hd)]]
    reduced=[gcdgeo(F,G) for F in out]
    E0=rowdot([dcol(g) for g in L(a)],Rhat)
    E1=rowdot(L9,[dcol(g) for g in R(d)])
    ends=[gcdgeo(F,G) for F in [E0,E1]]
    print('opposite temporal laws raw/deflated',[t.degrees() for t in out],[t.degrees() for t in reduced],flush=True)
    return ends,reduced,G,ql,qr


def nonshared():
    ends,_,G,_,_=laws()
    K,live,D,_,_=raw_masks(False)
    D=gcdgeo(D,live)
    facs=sorted(D.factor()[1],key=lambda q:q[0].degrees())
    assert [(f.degrees(),m) for f,m in facs]==[((21,21),1),((23,20),1)]
    ER,A=[f for f,_ in facs]
    assert ER.gcd(ends[1]).degrees()==(21,21)
    assert all(A.gcd(x).total_degree()==0 for x in ends)
    return A,ends,G

def axis(f,k):
    sums={}
    for (i,j),u in f.to_dict().items():
        n=(j,i,i+j)[k]
        sums[n]=sums.get(n,0)+u
    return qp([sums.get(i,0) for i in range(max(sums,default=-1)+1)])

def good_A(F,p,a0):
    assert flint.fmpz(p).is_prime()
    C,a,b,red,ev,spec=residue(p,a0,0)
    f=C([red(q) for q in monic(F).coeffs()])
    assert f.degree()==F.degree() and f(a)==0 and f.derivative()(a)!=0
    return int(f.derivative()(a))

def projective(p,a0,b0,E,G,p0,p1,mark):
    C,a,b,red,ev,spec=residue(p,a0,b0)
    assert all(ev(g)!=0 for g in E+G)
    q=site(C,a,b,0)
    assert q is not None and any(q[0]) and q[2][0]!=0 and sum(q[2])%p!=0
    assert q[3:5]==[p0,p1] and q[-1][2:]==[0,0,mark] and mark!=0
    return q[3:5]

def verify_axes(A,E,G):
    f0=axis(A,0)
    assert f0.degree()==20
    fs={u.degree():(u,m) for u,m in f0.factor()[1]}
    assert set(fs)=={6,14} and all(m==1 for _,m in fs.values())
    assert (axis(G[19],0)%fs[14][0]).is_zero()
    assert (axis(G[7],0)%fs[6][0]).is_zero()
    print('a=1: exact degree 14 -> left second slope, degree 6 -> s-z')
    f1=axis(A,1)
    (q,m),=f1.factor()[1]
    assert m==1 and f1.degree()==q.degree()==23
    da=good_A(q,17,8)
    print('b=1: degree 23, good place (17,8,1), projectivity',
          projective(17,8,1,E,G,[11,1],[8,16],13),13)
    f2=axis(A,2)
    fs={u.degree():(u,m) for u,m in f2.factor()[1]}
    assert set(fs)=={1,41} and f2.degree()==42
    assert all(m==1 for _,m in fs.values()) and (axis(G[0],2)%fs[1][0]).is_zero()
    da=good_A(fs[41][0],19,7)
    print('a=b: forbidden a=0 and degree 41; good place (19,7,7), projectivity',
          projective(19,7,7,E,G,[1,3],[14,7],13),13)

def divide_monic(R,H,F):
    assert H and H[-1]==qp([1])
    n=len(R)-len(H)
    assert n>=0
    r=R[:]
    out=[qp() for _ in range(n+1)]
    while len(r)>=len(H):
        k=len(r)-len(H)
        q=r.pop()
        out[k]=q
        for j in range(len(H)-1):
            r[j+k]=(r[j+k]-q*H[j])%F
        while r and r[-1].is_zero():r.pop()
    assert not r
    return out

def exhaust(F,A,B,g,expected_degree,expected_steps):
    F=monic(F)
    bf,ev,gcd=number_field(F)
    R=gcd(bf(A),bf(B))
    assert len(R)-1==expected_degree
    steps=[]
    while len(R)>1:
        H=gcd(R,bf(g))
        assert len(H)>1
        steps.append(len(H)-1)
        R=divide_monic(R,H,F)
    assert steps==expected_steps and len(R)==1
    return steps

def whole_place(F,A,B,G,E,p,a0,b0):
    da=good_A(F,p,a0)
    C,a,b,red,ev,spec=residue(p,a0,b0)
    R,S=map(spec,(A,B))
    assert R.degree()==20 and R.gcd(S)==C([-b0,1])
    assert R.derivative()(b)!=0 and all(ev(g)!=0 for g in G+E)
    return C,a,b,da,int(R.derivative()(b))

def right_origin(C,a,b):
    data,dp,beta,u,L9=measure(C,a,b)
    a,b,d,s,z,v,J,_,_,R9,D0,Da,E0,Ed,*_=data
    l0,l1=dp(D0,R9),dp(Da,R9)
    L7=[l0*q-l1*p for p,q in zip(D0,Da)]
    assert z==1
    m,cols,pairs=mat(C,b,1-a,1-z,1-s,L7,False,J,v,u,D0,Da,E0,Ed,dp)
    assert m[-1][:3]==[0,0,0] and det3([v[:3] for v in m[:3]])==0
    c=cofactors(C,m)
    assert any(t!=0 for t in c[:3]) and c[3:]==[0,0]
    return list(map(int,m[-1])),list(map(int,c))

def verify_outer(A,E,G):
    *_,zD,zN=width_rows()
    for k,BB in enumerate([zN,zN-zD]):
        B=gcdgeo(BB,G)
        assert B.degrees()==[(4,4),(4,2)][k]
        norm=dv(A.resultant(B,'b'))
        exp=[{1:4,8:6,12:1,104:1},{1:4,4:1,8:6,12:1,56:1}][k]
        facs=norm.factor()[1]
        assert norm.degree()==[168,124][k]
        assert len(facs)==len(exp) and {f.degree():m for f,m in facs}==exp
        allF={f.degree():f for f,m in facs}
        sm=[[(1,0,2,[2]),(8,3,1,[1]),(12,5,1,[1])],
            [(1,0,2,[2]),(4,7,1,[1]),(8,3,2,[1,1]),(12,5,1,[1])]][k]
        print('outer',k,'exact resultant',norm.degree(),exp)
        for dg,gi,gcd_deg,expect_steps in sm:
            steps=exhaust(allF[dg],A,B,G[gi],gcd_deg,expect_steps)
            print('  guard fiber',dg,'gcd degree',gcd_deg,'index',gi,'saturation',steps)
        if k==0:
            C,a,b,da,db=whole_place(allF[104],A,B,G,E,37,7,7)
            assert da!=0 and db!=0
            print('  degree 104: (37,7,7), derivatives',da,db,'projectivity',
                  projective(37,7,7,E,G,[32,12],[17,17],27),27)
        else:
            C,a,b,da,db=whole_place(allF[56],A,B,G,E,23,6,13)
            print('  degree 56: (23,6,13), derivatives',da,db,
                  'actual right temporal row / cofactors',right_origin(C,a,b))


# Temporal-rank-loss receipt, independent of the larger shape-live projection.
from itertools import count
from math import gcd as igcd, lcm as ilcm
from time import monotonic

def primitive_dict(R):
    D=R.to_dict()
    dd=ilcm(*(int(v.denominator) for v in D.values()))
    zz={k:int(v.numerator)*(dd//int(v.denominator)) for k,v in D.items()}
    g=igcd(*[abs(c) for c in zz.values()])
    return {k:v//g for k,v in zz.items()}

def reconstruct(A,B,label):
    Aa,Bb=primitive_dict(A),primitive_dict(B)
    m,n=A.degrees()[1],B.degrees()[1]
    bound=sum(abs(v) for v in Aa.values())**n*sum(abs(v) for v in Bb.values())**m
    degree=A.degrees()[0]*n+B.degrees()[0]*m
    M=1; coeffs=[0]*(degree+1); used=0
    for p in count((1<<60)+39,2):
        if not flint.fmpz(p).is_prime():continue
        K=flint.nmod_mpoly_ctx.get(('a','b'),modulus=p)
        A0=K.from_dict({k:c%p for k,c in Aa.items()})
        B0=K.from_dict({k:c%p for k,c in Bb.items()})
        if A0.degrees()[1]!=m or B0.degrees()[1]!=n:continue
        r=A0.resultant(B0,'b')
        assert r.is_zero() or r.degrees()[1]==0
        dd=r.to_dict();inv=pow(M,-1,p)
        coeffs=[u+M*((dd.get((i,0),0)-u)*inv%p) for i,u in enumerate(coeffs)]
        M*=p;used+=1
        if M>2*bound:break
    c=[u-M if 2*u>M else u for u in coeffs]
    assert all(abs(u)<=bound for u in c)
    out=flint.fmpz_poly(c)
    print(label,'degree',out.degree(),'CRT count',used,'bound bits',bound.bit_length(),
          'modulus bits',M.bit_length(),flush=True)
    return out

def constraints():
    A,E,G=nonshared()
    K,live,D,g0,g1=raw_masks(False)
    rr=[gcdgeo(t,live) for t in (g0,g1)]
    assert all((x%E[1]).is_zero() for x in rr)
    BB=[t//E[1] for t in rr]
    assert [x.degrees() for x in BB]==[(22,22),(34,35)]
    return A,BB,G,E

def pair_of_factors(N):
    fs=N.factor()[1]
    expected={(1,44):1,(3,1):4,(20,1):1,(56,1):1,(60,1):1,(114,1):1,
        (124,1):1,(8,2):2,(12,2):2,(12,3):1,(8,4):1,(2,8):1,(1,14):1,(2,14):1,(8,36):1}
    dd={}
    for f,m in fs:dd.setdefault((f.degree(),m),[]).append(f)
    assert {k:len(v) for k,v in dd.items()}==expected
    def pick(d,m,lc=None):
        ll=dd[d,m]
        if lc is not None:ll=[f for f in ll if int(f[f.degree()])==lc]
        f,=ll
        return f,monic(qp([int(z) for z in f.coeffs()]))
    return pick

def powerset_saturate(Q,guard,F,gcd):
    loops=[]
    while len(Q)>1:
        H=gcd(Q,guard)
        if len(H)==1:break
        loops.append(len(H)-1)
        Q=divide_monic(Q,H,F)
    return Q,loops

def small_exact(F,A,B,C,guard,edegs,gdeg,steps):
    bs,ev,gcd=number_field(F)
    Pol=[bs(f) for f in (A,B,C)]
    assert [len(f)-1 for f in Pol]==edegs
    Z=gcd(gcd(Pol[0],Pol[1]),Pol[2])
    assert len(Z)-1==gdeg
    if guard is not None:Z,actual=powerset_saturate(Z,bs(guard),F,gcd)
    else:actual=[]
    assert actual==steps and len(Z)==1
    print('exact small fiber',F.degree(),'true b degrees',edegs,'gcd degree',gdeg,
          'guard removals',steps,flush=True)

def cf_spec(f,K,z,p):
    def red(c):return int(c.numerator)*pow(int(c.denominator),-1,p)%p
    return K([K([red(c) for c in v.coeffs()])(z) for v in f])

def small_saturated(F,A,B,C,guard,p,a0,deg,removals,key):
    da=good_A(F,p,a0)
    bs,ev,gcd=number_field(F)
    first=bs(A)
    if guard is not None:first,removed=powerset_saturate(first,bs(guard),F,gcd)
    else:removed=[]
    assert removed==removals and len(first)-1==deg
    K=flint.fmpz_mod_poly_ctx(p);a=K([a0])[0]
    X,Y,Z=[cf_spec(x,K,a,p) for x in (first,bs(B),bs(C))]
    assert X.degree()==deg and X.gcd(Y).gcd(Z).degree()==0
    print('saturated fiber',key,'whole unit after',removed,
          'at',p,a0,'simple derivative',da,'b degrees',
          [i.degree() for i in (X,Y,Z)],flush=True)

def large_unit(F,A,B,C,p,a0):
    da=good_A(F,p,a0)
    K,a,b,red,ev,spec=residue(p,a0,0)
    X,Y,Z=map(spec,(A,B,C))
    assert X.degree()==20 and X.gcd(Y).gcd(Z).degree()==0
    print('large empty fiber',F.degree(),p,a0,'simple derivative',da,
          'retained b degrees',[i.degree() for i in (X,Y,Z)],flush=True)

def large_linear(F,A,B,C,p,a0,b0,g=None):
    da=good_A(F,p,a0)
    K,a,b,red,ev,spec=residue(p,a0,b0)
    X,Y,Z=map(spec,(A,B,C))
    root=K([-b0,1])
    assert X.degree()==20 and X.gcd(Y).gcd(Z)==root
    db=int(X.derivative()(b))
    assert db!=0
    if g is not None:assert X.gcd(spec(g))==root
    print('large whole simple width',F.degree(),p,a0,b0,'derivatives',da,db,
          'b degrees',[i.degree() for i in (X,Y,Z)],flush=True)
    return K,a,b,ev

def replay_temporal(secondary=False):
    A,(B,C),G,E=constraints()
    N=reconstruct(A,B,'first affine norm')
    assert N.degree()==924
    get=pair_of_factors(N)
    assert list(get(1,44)[0].coeffs())==[0,1] and list(get(1,14)[0].coeffs())==[-1,1]
    ax=axis(A,0);ff={t.degree():t for t,m in ax.factor()[1] if m==1}
    assert ax.degree()==20 and set(ff)=={6,14}
    assert (axis(G[19],0)%ff[14]).is_zero() and (axis(G[7],0)%ff[6]).is_zero()
    print('a=0 and a=1 excluded by exact width guards',flush=True)
    for coeffs,lead,gdeg in [([-2,21,-56,42],42,0),([-1,12,-36,30],30,0),
                            ([-3,39,-125,110],110,1),([-4,54,-180,165],165,1)]:
        raw,F=get(3,1,lead)
        assert list(raw.coeffs())==coeffs
        degs=[19,21,34] if gdeg==0 else [20,22,35]
        small_exact(F,A,B,C,None if gdeg==0 else G[1],degs,gdeg,[1] if gdeg else [])
    raw,F=get(2,8)
    assert list(raw.coeffs())==[2,-9,12]
    small_exact(F,A,B,C,None,[17,20,32],0,[])
    raw,F=get(2,14)
    assert list(raw.coeffs())==[6,-33,55]
    small_exact(F,A,B,C,G[1],[20,22,35],2,[1,1])
    for d,m,lc,gi,p,a0,deg,rs in [
       (8,2,6300,3,31,9,18,[1,1]),
       (8,2,22680,None,19,8,19,[]),
       (12,2,12251250,17,23,20,19,[1]),
       (12,2,948062981250,8,17,6,19,[1]),
       (12,3,None,4,37,7,18,[1,1]),
       (8,4,None,1,17,14,19,[1]),
       (8,36,None,3,19,13,14,[1,1,1,1,1,1])]:
       _,F=get(d,m,lc)
       small_saturated(F,A,B,C,None if gi is None else G[gi],p,a0,deg,rs,(d,m,lc))
    for d,p,a0 in [(114,17,11),(124,23,13)]:
       _,F=get(d,1)
       large_unit(F,A,B,C,p,a0)
    for d,gi,p,a0,b0,Ndeg in [(20,6,23,20,5,250),(60,16,31,10,5,694)]:
       raw,F=get(d,1)
       large_linear(F,A,B,C,p,a0,b0,G[gi])
       n=reconstruct(A,G[gi],'exact guard norm %s'%gi)
       assert n.degree()==Ndeg and (n%raw).is_zero()
    _,F=get(56,1)
    K,a,b,ev=large_linear(F,A,B,C,23,6,13)
    assert all(ev(g)!=0 for g in E+G)
    row,cof=right_origin(K,a,b)
    assert row==[0,0,0,16,14] and cof==[18,7,11,0,0]
    print('degree 56 actual right temporal row and unit cofactors',row,cof,flush=True)
    if secondary:
       other=reconstruct(A,C,'second affine norm')
       assert other.degree()==1455
       target=N.gcd(other)
       assert target.degree()==686
       expected=N//(int(N.content())*(1 if N[N.degree()]>0 else -1))
       assert target//int(target.content())==expected//(get(114,1)[0]*get(124,1)[0])
    print('entire actual temporal rank-loss / right raw affine loss excluded on F_R',flush=True)

def pair_width():
    P,V,H,C1,C2,U,S,BN,Rhat,L9hat,alpha,beta,K,guards,zD,zN=width_rows()
    D0=[one0]+[zero0]*4;Da=[(i+1)*aa**i for i in range(5)]
    E0=[one0]*5;Ed=[dcol(d**i-(1-d)*i*d**(i-1) if i else one) for i in range(5)]
    l0raw,l1raw=rowdot(D0,Rhat),rowdot(Da,Rhat)
    G=l0raw.gcd(l1raw);l0,l1=l0raw//G,l1raw//G
    L7=[l0*u-l1*v for u,v in zip(Da,D0)]
    G=L7[0]
    for x in L7[1:]:G=G.gcd(x)
    L7=[x//G for x in L7]
    r0raw,r1raw=rowdot(L7,E0),rowdot(L7,Ed)
    Gr=r0raw.gcd(r1raw);r0,r1=r0raw//Gr,r1raw//Gr
    eL=sum((toC(Rhat[j])*N[i][j]*s**(i+1) for i in range(5) for j in range(5)),zero)
    eR=sum((toC(L7[i])*N[i][j]*s*(1-s)**j for i in range(5) for j in range(5)),zero)
    def adj(w,e):
        Pw=prim(s*s*(s-w)**2)
        return qdiv(w**5*e-30*Pw*e.compose(a,b,w),s*(s-w))
    AL=adj(a,eL);AR=adj(b,eR)
    assert 210*fs(AL,C2,H,3)==alpha
    assert 210*dcol(AL)==-aa**4*l0raw and 210*dcol(AR)==-bb**4*r0raw
    gs=guards+[K,l0,l1,r0,r1]
    return H,C1,C2,U,S,BN,alpha,beta,zD,zN,AL,AR,l0,r0,l1,r1,l0raw,r0raw,gs
def row_temporal_left(H,C2,EL,l0,l1):
    return row_temporal(a,C2,H,EL,l0,l1,False)
def row_temporal_right(zD,zN,ER,r0,r1):
    return row_temporal(b,zD-zN,zD,ER,r0,r1,True)
def row_temporal(w,XN,XD,E,l0,l1,right):
    A0,A1=map(toC,(l0,l1))
    O=[]
    for i in range(5):
        q=(1-s)**i if right else s**i
        t=qdiv(E*((w-s)*A1*q.compose(a,b,zero)-s*A0*q.compose(a,b,w))-w*A1*toC(dcol(E))*q,s)
        assert t.degrees()[2]<=3
        O.append(fs(t,XN,XD,3))
    GG=O[0]
    for t in O[1:]:GG=GG.gcd(t)
    return [t//GG for t in O],GG
def moment_minors(H,C2,U,S,BN,alpha,beta):
    wt=s*(1-s)*(s-a)*(s-d)
    ints=[dcol(it(wt,j)) for j in range(7)]
    def dt(idx):
        M=[[ints[j+k] for k in idx] for j in range(3)]
        d=det3(M)
        v=sum((s**j*det3([[s**k for k in idx] if i==j else list(map(toC,row)) for i,row in enumerate(M)]) for j in range(3)),zero)
        assert v.degrees()[2]<=6
        return alpha*BN*S*d+U*beta*fs(v,C2,H,6)
    minors={idx:dt(idx) for idx in combinations(range(5),3)}
    g=next(iter(minors.values()))
    for t in minors.values():g=g.gcd(t)
    return {k:t//g for k,t in minors.items()},g
def shape_row(O,Ms):
    Q=[]
    for k in range(5):
        idx=[j for j in range(5) if j!=k]
        Q.append((-1)**k*sum(((-1)**i*O[j]*Ms[tuple(c for c in idx if c!=j)] for i,j in enumerate(idx)),zero0))
    Qg=Q[0]
    for z in Q[1:]:Qg=Qg.gcd(z)
    return [q//Qg for q in Q],Qg
def mass_relation(Q,datas):
    H,C1,C2,U,S,BN,alpha,beta,zD,zN,EL,ER,l0,r0,l1,r1,l0raw,r0raw,guards=datas
    ERz=fs(ER,zD-zN,zD,3)
    I0,I1,I2=map(dcol,[it(W*V,0),it(W*V,1),it(W*V,2)])
    AN=C2*(C2-aa*H)
    M=alpha*(I1*I1-I0*I2)+U*beta*AN
    L=[l0*aa**i*zN-(l1*(aa*zD-zN) if i==0 else zero0) for i in range(5)]
    R=[r0*(1-bb)**i*(H-C2)-r1*(bb*H-(H-C2)) for i in range(5)]
    G=M*bb**5*r0raw*r1
    F=210*ERz*aa**5*l0raw*l1
    g=G.gcd(F);G,F=G//g,F//g
    mark=sum(((G*l-F*r)*q for l,r,q in zip(L,R,Q)),zero0)
    return mark
def calc(verbose=True):
    d=pair_width()
    H,C1,C2,U,S,BN,alpha,beta,zD,zN,EL,ER,l0,r0,l1,r1,l0raw,r0raw,guards=d
    M,gM=moment_minors(H,C2,U,S,BN,alpha,beta)
    OR,gOR=row_temporal_right(zD,zN,ER,r0,r1)
    Q,gR=shape_row(OR,M)
    OL,gOL=row_temporal_left(H,C2,EL,l0,l1)
    QL,gL=shape_row(OL,M)
    assert all((Q[0]*x-QL[0]*y).is_zero() for x,y in zip(QL,Q))
    if verbose:
        print('right Q profile degrees',[q.degrees() for q in Q], 'right/left common scales',gR.degrees(),gL.degrees(),
              'moment common',gM.degrees(),'outer common',gOR.degrees(),flush=True)
    z=mass_relation(Q,d)
    print('mass ratio projection is identically zero?',z.is_zero(),flush=True)
    return Q,gR,d

def q4_factor_lookup(N):
    fs=N.factor()[1]
    want={(1,60):1,(8,1):1,(468,1):1,(8,2):1,(12,2):2,(20,2):1,
          (60,2):1,(8,4):1,(12,5):1,(2,9):1,(2,18):1,(8,60):1}
    keys={}
    for f,m in fs:keys.setdefault((f.degree(),m),[]).append(f)
    assert {k:len(v) for k,v in keys.items()}==want
    def get(d,m,lc=None):
        q=keys[d,m]
        if lc is not None:q=[f for f in q if int(f[f.degree()])==lc]
        f,=q
        return f,monic(qp([int(c) for c in f.coeffs()]))
    return get

def q4_small(F,A,D,g,p,a0,true_degs,res_degs,steps,key):
    da=good_A(F,p,a0)
    bs,ev,gcd=number_field(F)
    A,D=map(bs,[A,D])
    assert (len(A)-1,len(D)-1)==true_degs
    if g is not None:A,actual=powerset_saturate(A,bs(g),F,gcd)
    else:actual=[]
    assert actual==steps
    K=flint.fmpz_mod_poly_ctx(p);a=K([a0])[0]
    L,R=[cf_spec(z,K,a,p) for z in (A,D)]
    assert L.degree()==len(A)-1
    assert (L.degree(),R.degree())==res_degs and L.gcd(R)==K([1])
    print('small q4 fiber',key,'exact local degrees',true_degs,'guard removals',steps,
          'whole unit at',(p,a0),'simple derivative',da,'retained degrees',res_degs,flush=True)

def q4_linear(F,A,D,p,a0,b0,guard=None):
    da=good_A(F,p,a0)
    K,a,b,red,ev,spec=residue(p,a0,b0)
    L,R=map(spec,[A,D])
    assert L.degree()==20 and L.gcd(R)==K([-b0,1])
    if guard is not None:assert L.gcd(spec(guard))==K([-b0,1])
    db=int(L.derivative()(b))
    assert db!=0
    print('whole simple q4 fiber',F.degree(),p,a0,b0,'derivatives',da,db,flush=True)
    return K,a,b,ev

def replay_q4():
    A,E,G=nonshared()
    Q,gR,data=calc(True)
    assert [f.degrees() for f in Q]==[(33,32)]+[(34,32)]*4
    assert mass_relation(Q,data).is_zero()
    D=Q[4]
    N=reconstruct(A,D,'rank-four right quartic drop norm')
    assert N.degree()==1386
    get=q4_factor_lookup(N)
    assert list(get(1,60)[0].coeffs())==[0,1]
    for d,m,lc,gi,p,a0,td,rd,steps in [
       (8,1,None,None,19,8,(19,31),(19,31),[]),
       (8,2,None,1,17,14,(20,32),(19,32),[1]),
       (12,2,12251250,17,23,20,(20,32),(19,31),[1]),
       (12,2,948062981250,8,17,6,(20,32),(19,32),[1]),
       (8,4,None,3,19,12,(20,32),(18,32),[1,1]),
       (12,5,None,4,37,7,(20,32),(18,32),[1,1]),
       (2,9,None,None,17,7,(17,29),(17,29),[]),
       (2,18,None,1,19,7,(20,32),(17,32),[1,1,1]),
       (8,60,None,3,19,13,(20,32),(14,32),[1,1,1,1,1,1])]:
        _,F=get(d,m,lc)
        q4_small(F,A,D,None if gi is None else G[gi],p,a0,td,rd,steps,(d,m,lc))
    for d,gi,p,a0,b0,gd in [(20,6,23,20,5,250),(60,16,31,10,5,694)]:
        raw,F=get(d,2)
        q4_linear(F,A,D,p,a0,b0,G[gi])
        R=reconstruct(A,G[gi],'q4 exact guard norm '+str(gi))
        assert R.degree()==gd and (R%raw).is_zero()
    _,F=get(468,1)
    K,a,b,ev=q4_linear(F,A,D,53,26,23)
    assert all(ev(g)!=0 for g in G+E)
    fit=site(K,a,b,1)
    assert fit is not None and any(fit[1]) and fit[2][0]!=0 and sum(fit[2])%53!=0
    assert fit[2]==[35,28,18,33] and fit[3:5]==[[20,22],[6,1]]
    assert fit[-1][2:]==[0,0,15]
    print('degree 468 actual right shape, two oriented first pools, physical mismatch',
          fit[2:5],fit[-1][-1],flush=True)
    print('nonshared right shape-live Q has true degree four',flush=True)

def plateau_site(K,a,b):
    data,dp,beta,u,L9=measure(K,a,b)
    a,b,d,s,z,v,J,_,_,R9,D0,Da,E0,Ed,S,C,H,I0,I1,I2=data
    l0,l1=dp(D0,R9),dp(Da,R9)
    L7=[l0*q-l1*p for p,q in zip(D0,Da)]
    r=mat(K,b,1-a,1-z,1-s,L7,False,J,v,u,D0,Da,E0,Ed,dp)
    assert r
    X=K.gen();Y=1-X;zero=K([0])[0]
    rc=cofactors(K,r[0])
    if all(x==0 for x in rc):return 'right rank loss',
    QR=sum((c*p for c,p in zip(rc,r[1])),K([0]));Q=QR(Y)
    R=inv_shape(K,b,r[2],QR)
    rr=interpret(K,b,R)
    if rr is None:return 'right hull pivot',
    tr,PR=rr
    h=a/2
    if any(Q(x)==0 for x in [h,0,1,s,z]) or PR(1-h)==0:return 'live Q or right P left half',
    kap=Q(h)/(a*a*PR(1-h)/8)
    P=kap*PR(Y)
    if P(s)==0 or P(z)==0:return 'P singleton loss',
    Bf=-2*Q(0)/(a*a*l0)
    Tf=2*(l0*Q(a)+l1*Q(0))/(a**3*l0*l1)
    Xi=Bf+Tf*X
    LR=R[3]+R[2]/tr*Y
    if Xi(z)==0 or LR(z)==0:return 'site scale pivot',
    h0=Xi(s)*LR(s)/P(s);h1=Xi(z)*LR(z)/P(z)
    HH=(h0*(X-z)-h1*(X-s))/(s-z)
    Lh=Xi[1]*LR[1]-P[1]*HH[1]
    G=(I1-s*I0)*Q(z)/(a*b*kap*Xi(z)*LR(z))
    R0,R1=r[2]
    BR=Y*(Y-b)*(Y-b/2)+tr*(Y-b/2)*(b*R0-(R0-R1)*Y)
    qfactor=X*(X-1)*(X-d)*Q
    mu=sum((qfactor[i]/(i+1) for i in range(len(qfactor))),zero)
    Wa=mu-J*Q(s)/(u*v*(a-s))
    fa=-a*a/2
    fRa=(1-a)**2*(a-d)/b
    gap=Q(a)-fa*P(a)
    a1=a*a*l1/2
    lt=fa*a1*(Xi(a)*(fRa/kap-fa)+BR(a)*HH(a))*Wa
    rt=G*Lh*a*(a-1)*gap
    ans=lt-rt
    return ('plateau',list(map(int, [lt,rt,ans,G,Lh,Wa,kap,tr])),
      [list(map(int,f.coeffs())) for f in (Q,P,Xi,LR,HH,BR)],list(map(int,rc)))

def exact_pool_line(Q,w,l0,l1):
    q=Q
    e0,ew,w2,qh=map(dcol,(q.compose(a,b,zero),q.compose(a,b,w),w,q.compose(a,b,w/2)))
    q3,q4=dcol(q,3),dcol(q,4)
    # Common width-only denominator for the five coordinate linear forms.
    buf=8*l0*l1*qh
    Wf=w2**3*l0*l1*q4
    Tf=2*(l0*ew+l1*e0)
    Af=w2**3*l0*l1*(q3+3*w2*q4/2)+buf+(l0-l1)*Tf
    Bf=-2*w2*l1*e0
    g=Af.gcd(Bf);A,B=Af//g,Bf//g
    p1=Tf*A-Wf*B
    p0=buf*B-w2/2*p1
    g=p0.gcd(p1)
    return p0//g,p1//g

def exact_first_mark():
    dims=pair_width()
    H,C1,C2,U,S,BN,alpha,beta,zD,zN,EL,ER,l0,r0,l1,r1,l0raw,r0raw,guards=dims
    M,_=moment_minors(H,C2,U,S,BN,alpha,beta)
    OR,_=row_temporal_right(zD,zN,ER,r0,r1)
    OL,_=row_temporal_left(H,C2,EL,l0,l1)
    QR,_=shape_row(OR,M)
    QL,_=shape_row(OL,M)
    for i in range(5):
       for j in range(i):
           assert (QL[i]*QR[j]-QL[j]*QR[i]).is_zero()
    assert not QR[0].is_zero() and not QL[0].is_zero()
    kk=QL[0]//QR[0]
    assert kk.total_degree()==0 and not kk.is_zero()
    assert all(x==kk*y for x,y in zip(QL,QR))
    # Use the common left-normalized monomial cofactor vector to match
    # the previously defined primitive projectivity polynomial.
    Q=sum((toC(t)*s**i for i,t in enumerate(QL)),zero)
    L=exact_pool_line(Q,a,l0,l1)
    R=exact_pool_line(Q.compose(a,b,1-s),b,r0,r1)
    D=gcdgeo(L[0]*R[1]+L[1]*(R[0]+R[1]),guards)
    assert D.degrees()==(111,107)
    return D

def saved_replay():
    F,E,G=nonshared()
    Pi=exact_first_mark()
    for p,a0,b0,expected in [
        (29,3,21, [5,14,20,21,23,15,18,7]),
        (43,34,20,[23,16,7,32,18,36,28,1])]:
        K,a,b,red,ev,spec=residue(p,a0,b0)
        assert ev(F)==ev(Pi)==0 and all(ev(g)!=0 for g in E+G)
        grad=[ev(T.derivative(i)) for T in (F,Pi) for i in range(2)]
        det=grad[0]*grad[3]-grad[1]*grad[2]
        assert det!=0
        # Independently verify both literal fit matrices and same actual
        # Q/P shapes in this coefficient place, not only width polynomials.
        data,dp,beta,u,L9=measure(K,a,b)
        a,b,d,s,z,v,J,_,_,R9,D0,Da,E0,Ed,*_=data
        l0,l1=dp(D0,R9),dp(Da,R9)
        L7=[l0*q-l1*p for p,q in zip(D0,Da)]
        left=mat(K,a,d,s,s,R9,True,J,v,u,D0,Da,E0,Ed,dp)
        right=mat(K,b,1-a,1-z,1-s,L7,False,J,v,u,D0,Da,E0,Ed,dp)
        L,R=[cofactors(K,O[0]) for O in (left,right)]
        assert any(t!=0 for t in L) and any(t!=0 for t in R)
        X=K.gen();Y=1-X
        QL=sum((c*t for c,t in zip(L,left[1])),K([0]))
        QR=sum((c*t(Y) for c,t in zip(R,right[1])),K([0]))
        assert QL.degree()==QR.degree()==4 and all(t!=0 for t in [QL(0),QL(1),QR(0),QR(1)])
        assert QL*QR[4]==QR*QL[4]
        PL=interpret(K,a,inv_shape(K,a,left[2],QR))[1]
        PR=interpret(K,b,inv_shape(K,b,right[2],QR(Y)))[1]
        assert PL[0]*PR[1]+PL[1]*(PR[0]+PR[1])==0
        hit=plateau_site(K,a,b)
        assert hit[0]=='plateau' and hit[1]==expected
        print('simple F_R,Pi width witness',(p,a0,b0),'gradient',list(map(int,grad)),
              'Jacobian',int(det),'left/right/mark',hit[1][:3],flush=True)
        print('   exact measured shape',hit[2], 'scale/other units',hit[1][3:],
              'right cofactor',hit[3],flush=True)
    print('new ordinary plateau test is independent of the algebraic profile projectivity',flush=True)


import multiprocessing as mp
import gzip
import hashlib
import json
import sys
from time import monotonic

AB_INT=PROJ_INT=None

def raw_proj_prime(p):
    C=flint.nmod_mpoly_ctx.get(('a','b'),modulus=p)
    X=C.from_dict({ij:v%p for ij,v in AB_INT.items()})
    Y=C.from_dict({ij:v%p for ij,v in PROJ_INT.items()})
    if X.degrees()[1]!=20 or Y.degrees()[1]!=107:
        return p,None
    R=X.resultant(Y,'b')
    assert R.is_zero() or R.degrees()[1]==0
    return p,{i:int(c) for (i,j),c in R.to_dict().items()}

def exact_proj_factorization(A,P):
    global AB_INT,PROJ_INT
    AB_INT,PROJ_INT=map(primitive_dict,(A,P))
    B=sum(abs(v) for v in AB_INT.values())**107*sum(abs(v) for v in PROJ_INT.values())**20
    assert B.bit_length()==22986
    d=23*107+111*20
    ps=[]
    for p in count((1<<60)+39,2):
        if flint.fmpz(p).is_prime():ps.append(p)
        if len(ps)==400:break
    R=[0]*(d+1);M=1;n=0;now=monotonic()
    with mp.get_context('fork').Pool(3) as pool:
        for p,rem in pool.imap(raw_proj_prime,ps):
            if rem is None:continue
            u=pow(M,-1,p)
            R=[x+M*((rem.get(i,0)-x)*u%p) for i,x in enumerate(R)]
            M*=p;n+=1
            if n%24==0 or M>2*B:
                print('projectivity CRT primes',n,'bits',M.bit_length(),'bound bits',B.bit_length(),
                      'seconds %.3f'%(monotonic()-now),flush=True)
            if M>2*B:break
            if monotonic()-now>1050:
                raise TimeoutError('bounded CRT did not reach the exact coefficient threshold')
    assert n==384 and M.bit_length()==23041 and M>2*B
    out=[x-M if 2*x>M else x for x in R]
    assert all(abs(x)<=B for x in out)
    N=flint.fmpz_poly(out)
    assert N.degree()==4591
    factors=N.factor()[1]
    print('exact projectivity norm',N.degree(),'factors',[(f.degree(),m) for f,m in factors],flush=True)
    return factors

def preverified_factorization(path):
    with open(path,'rb') as f:blob=f.read()
    assert hashlib.sha256(blob).hexdigest()=='a5194858944748ae22ffe7c0953e572d0317d5320e15dcbfc5e7de378db605d0'
    facets=[(flint.fmpz_poly(t),m) for t,m in json.loads(gzip.decompress(blob))]
    print('using the SHA-verified factor output of the recorded full exact CRT; still checking each fibre',flush=True)
    return facets

def exact_lookup(fs):
    S={}
    for f,m in fs:S.setdefault((f.degree(),m),[]).append(f)
    assert sum(f.degree()*m for f,m in fs)==4591
    assert {k:len(v) for k,v in S.items()}=={
        (1,152):1,(3,1):4,(56,1):1,(1579,1):1,(8,5):1,(12,6):1,(20,6):1,(60,6):1,
        (12,8):1,(8,11):1,(8,12):1,(1,14):1,(12,15):1,(2,31):1,(2,64):1,(8,192):1}
    def get(d,m,ld=None):
        nn=S[d,m]
        if ld is not None:nn=[f for f in nn if int(f[f.degree()])==ld]
        f,=nn
        return f,monic(qp([int(x) for x in f.coeffs()]))
    return get

def two_projective_small(F,A,P,guard,p,a0,expected,saturations,key):
    da=good_A(F,p,a0)
    bs,ev,gcd=number_field(F)
    Ax,pix=bs(A),bs(P)
    if guard is None:removed=[]
    else:Ax,removed=powerset_saturate(Ax,bs(guard),F,gcd)
    assert removed==saturations
    K=flint.fmpz_mod_poly_ctx(p);a=K([a0])[0]
    X,Y=[cf_spec(i,K,a,p) for i in (Ax,pix)]
    assert X.degree()==len(Ax)-1 and [X.degree(),Y.degree()]==expected
    assert X.gcd(Y)==K([1])
    print('full projectivity small fibre',key,'exact removals',removed,'unit at',p,a0,
          'derivative',da,'retained b degrees',expected,flush=True)

def proj_linear(F,A,P,p,a0,b0):
    da=good_A(F,p,a0)
    K,a,b,red,ev,spec=residue(p,a0,b0)
    X,Y=spec(A),spec(P)
    assert X.degree()==20 and X.gcd(Y)==K([-b0,1])
    return K,a,b,da,int(X.derivative()(b)),X,ev,spec

def complete_factor_fibres(A,P,E,G,factors):
    get=exact_lookup(factors)
    assert list(get(1,152)[0].coeffs())==[0,1] and list(get(1,14)[0].coeffs())==[-1,1]
    fa=axis(A,0)
    fa0=fa.factor()[1]
    assert fa.degree()==20 and sorted((g.degree(),m) for g,m in fa0)==[(6,1),(14,1)]
    for B,m in fa0:
        assert (axis(G[7 if B.degree()==6 else 19],0)%B).is_zero()
    print('linear a=0 and a=1 factors excluded by original exact width guards',flush=True)
    for d,m,lc,gi,p,a0,ds,rm in [
      (3,1,30,None,23,10,[19,106],[]),
      (3,1,42,None,19,2,[19,105],[]),
      (3,1,110,1,43,24,[19,107],[1]),
      (3,1,165,1,23,14,[19,107],[1]),
      (8,5,None,None,19,8,[19,104],[]),
      (12,6,None,8,17,6,[19,107],[1]),
      (12,8,None,17,23,20,[19,103],[1]),
      (8,11,None,1,17,14,[19,107],[1]),
      (8,12,None,3,31,9,[18,107],[1,1]),
      (12,15,None,4,37,7,[18,107],[1,1]),
      (2,31,None,None,19,6,[17,98],[]),
      (2,64,None,1,19,5,[17,106],[1,1,1]),
      (8,192,None,3,37,33,[14,107],[1,1,1,1,1,1])]:
        _,F=get(d,m,lc)
        two_projective_small(F,A,P,None if gi is None else G[gi],p,a0,ds,rm,(d,m,lc))
    *_,zD,zN=width_rows()
    Z=gcdgeo(zN-zD,G)
    assert Z.degrees()==(4,2)
    for d,m,guard,nm,p,a0,b0,Dg in [
       (56,1,Z,'z=1',23,6,13,124),
       (20,6,G[6],'U',23,20,5,250),
       (60,6,G[16],'beta',31,10,5,694)]:
        raw,F=get(d,m)
        K,a,b,da,db,X,ev,spec=proj_linear(F,A,P,p,a0,b0)
        assert db!=0 and X.gcd(spec(guard))==K([-b0,1])
        if d==56:
           N=dv(A.resultant(guard,'b'))
           assert N.degree()==Dg and (N%F).is_zero()
        else:
           N=reconstruct(A,guard,'full projectivity exact guard '+nm)
           assert N.degree()==Dg and (N%raw).is_zero()
        print('full exact guard fibre',d,nm,'whole simple root',(p,a0,b0),'derivatives',da,db,flush=True)
    _,F=get(1579,1)
    K,a,b,da,db,X,ev,spec=proj_linear(F,A,P,29,3,21)
    assert (da,db)==(23,0)
    assert all(ev(g)!=0 for g in E+G)
    hit=plateau_site(K,a,b)
    assert hit[0]=='plateau' and hit[1]==[5,14,20,21,23,15,18,7]
    assert hit[2][:2]==[[16,23,1,6,10],[20,3]]
    assert hit[3]==[6,10,20,28,22]
    print('degree1579 full b-fibre at (29,3,21) has left ordinary unit mismatch',
          hit[1][:3],'; no simple-b lift used',flush=True)
    print('all nineteen exact projectivity fibres excluded; entire nonshared right fixed factor is empty',flush=True)

def left_mask():
    ends,_,G,_,_=laws()
    K,live,D,g0,g1=raw_masks(True)
    D=gcdgeo(D,live)
    ps=sorted(D.factor()[1],key=lambda e:e[0].degrees())
    assert [(f.degrees(),m) for f,m in ps]==[((16,14),1),((36,34),1)]
    EL,A=[f for f,m in ps]
    assert EL.gcd(ends[0]).degrees()==(16,14)
    return A,ends,G
def compact_right_pair(K,a,b,check_fit=True):
    data,dp,beta,u,L9=measure(K,a,b)
    a,b,d,s,z,v,J,_,_,R9,D0,Da,E0,Ed,S,C,H,I0,I1,I2=data
    l0,l1=dp(D0,R9),dp(Da,R9)
    L7=[l0*q-l1*p for p,q in zip(D0,Da)]
    r0,r1=dp(L7,E0),dp(L7,Ed)
    l=mat(K,a,d,s,s,R9,True,J,v,u,D0,Da,E0,Ed,dp)
    assert l
    X=K.gen();Y=1-X;zero=K([0])[0]
    lc=cofactors(K,l[0])
    if all(x==0 for x in lc):return 'left rank loss',
    Q=sum((c*f for c,f in zip(lc,l[1])),K([0]))
    if any(Q(k)==0 for k in [0,1,a/2,1-b/2,s,z]):return 'Q active/endpoint guard',list(map(int,Q.coeffs()))
    L=inv_shape(K,a,l[2],Q)
    fin=interpret(K,a,L)
    if fin is None:return 'left sparse coordinates',
    tL,P=fin
    if check_fit:
        R=inv_shape(K,b,(r0,r1),Q(Y))
        if interpret(K,b,R) is not None:
           tR,PR=interpret(K,b,R)
           pp=P[0]*PR[1]+P[1]*(PR[0]+PR[1])
           if pp!=0:
              return 'first pool mismatch',int(pp),list(map(int,P.coeffs())),list(map(int,PR.coeffs()))
    e=1-b/2
    if P(e)==0 or P(s)==0 or P(z)==0:return 'P active guard',
    kap=b*b*P(e)/(8*Q(e))
    lam_L=L[3]+L[2]/tL*X
    Bf=-2*Q(1)/(b*b*r0)
    Tf=2*(r0*Q(d)+r1*Q(1))/(b**3*r0*r1)
    Xi=Bf+Tf*Y
    if lam_L(z)==0 or Xi(z)==0:return 'site mixed guard',
    H0=lam_L(s)*Xi(s)/P(s)
    H1=lam_L(z)*Xi(z)/P(z)
    HH=(H0*(X-z)-H1*(X-s))/(s-z)
    lam=lam_L[1]*Xi[1]-P[1]*HH[1]
    gam=(I1-s*I0)*Q(z)/(a*b*kap*lam_L(z)*Xi(z))
    h=a/2
    BL=X*(X-a)*(X-h)+tL*(X-h)*(a*l0-(l0-l1)*X)
    F=-b*b/(2*kap)
    fLd=d*d*(a-d)/a
    cf=X*(X-1)*(X-a)*Q
    mu=sum((cf[i]/(i+1) for i in range(len(cf))),zero)
    Wd=mu-J*Q(s)/(u*v*(d-s))
    tmp=F*b*b*r1/2*(Xi(d)*(fLd-F)+BL(d)*HH(d))*Wd
    V=gam*lam*d*(d-1)*(Q(d)-F*P(d))
    return 'right ordinary pair',list(map(int,[tmp,V,tmp-V,gam,lam,Wd,kap,tL])),[list(map(int,z.coeffs())) for z in [Q,P,lam_L,Xi,HH,BL]],list(map(int,lc))

import sys, gzip,json
from math import isqrt,gcd
from time import monotonic
def cols(g):
    ds={}
    for (i,j),v in g.to_dict().items():ds.setdefault(j,{})[i]=v
    return [qp([ds.get(j,{}).get(i,0) for i in range(max(ds.get(j,{}),default=-1)+1)]) for j in range(g.degrees()[1]+1)]
def red(f,p):
    return flint.nmod_poly([int(x.numerator)*pow(int(x.denominator),-1,p)%p for x in f.coeffs()],p)
def one_guard_root(F,A,B,p):
    try:
       C=red(F,p)
       X=[red(x,p)%C for x in A];Y=[red(x,p)%C for x in B]
    except ValueError:return None
    if C.degree()!=F.degree() or C.gcd(C.derivative()).degree()!=0:return None
    def trim(N):
       while N and N[-1].is_zero():N.pop()
       return N
    def inv(w):
       g,s,t=w.xgcd(C)
       if g.degree()!=0:raise ZeroDivisionError
       return s
    def rem(a,b):
       xx=a[:];r=inv(b[-1])
       while len(xx)>=len(b):
          n=len(xx)-len(b)
          c=(xx.pop()*r)%C
          for j in range(len(b)-1):
             xx[n+j]=(xx[n+j]-c*b[j])%C
          trim(xx)
       return xx
    X,Y=trim(X),trim(Y)
    try:
       while Y:X,Y=Y,rem(X,Y)
       if len(X)!=2:return None
       return (-X[0]*inv(X[1]))%C
    except ZeroDivisionError:return None
def recon(x,m,B):
 # Standard rational reconstruction; return a candidate only.
 if x==0:return F(0)
 r0,r1=m,x;t0,t1=0,1
 while r1>B:
    q,r=divmod(r0,r1)
    r0,r1=r1,r;t0,t1=t1,t0-q*t1
 if not r1 or not t1 or abs(t1)>B or gcd(r1,t1)!=1:return None
 return F(r1,t1)
def check_at(C,f,R):
 bs,ev,gcd=number_field(C)
 return ev(f,R)
def find_guard_root(F,A,B,cap=180):
 F=monic(F)
 XA,XB=cols(A),cols(B)
 M=1;degree=F.degree();r=[0]*degree;used=0;tt=monotonic()
 for p in count((1<<60)+39,2):
   if not flint.fmpz(p).is_prime():continue
   z=one_guard_root(F,XA,XB,p)
   if z is None:continue
   w=pow(M,-1,p)
   r=[x+M*((int(z[i])-x)*w%p) for i,x in enumerate(r)]
   M*=p;used+=1
   if used%12==0:
      print('guard root',degree,'prime count',used,'bits',M.bit_length(),'seconds',monotonic()-tt,flush=True)
      D=isqrt(M//2)
      g=[recon(x,M,D) for x in r]
      if all(x is not None for x in g):
         candidate=qp(g)
         print('  candidate rational max heights',
               max(int(c.numerator).bit_length() for c in g),max(int(c.denominator).bit_length() for c in g),flush=True)
         if check_at(F,A,candidate).is_zero() and check_at(F,B,candidate).is_zero():
             print('checked exact guard root',degree,used,monotonic()-tt,flush=True)
             return candidate
   if used>=cap:break
 return None
def saturate_linear(A,F,root):
 F=monic(F);bs,ev,gcd=number_field(F)
 G=bs(A)
 ct=0
 while len(G)>1:
    R=G[:];Q=[qp()]*(len(R)-1)
    for i in range(len(R)-1,0,-1):
       u=R[i];Q[i-1]=u
       R[i-1]=(R[i-1]+u*root)%F
    if not R[0].is_zero():break
    G=Q;ct+=1
 return ct,G
def compact_Z():
   p,q,H,C1,C2,*_=width_rows()
   T=s*(1-s)*(s-d);B0=s**3*(1-s)*(s-a)**2*(s-d)
   A=[H*dcol(it(p*T,j+1))-C2*dcol(it(p*T,j)) for j in range(2)]
   B=[H**2*dcol(it(B0,j+2))-2*H*C2*dcol(it(B0,j+1))+C2**2*dcol(it(B0,j)) for j in range(2)]
   return A[0]*B[1]-A[1]*B[0]

def fit_actual(K,a,b):
    data,dp,beta,u,L9=measure(K,a,b)
    a,b,d,s,z,v,J,_,_,R9,D0,Da,E0,Ed,H,C1,C2,I0,I1,I2=data
    l0,l1=dp(D0,R9),dp(Da,R9)
    L7=[l0*q-l1*x for x,q in zip(D0,Da)]
    r0,r1=dp(L7,E0),dp(L7,Ed)
    assert all(x!=0 for x in [l0,l1,r0,r1])
    Left=mat(K,a,d,s,s,R9,True,J,v,u,D0,Da,E0,Ed,dp)
    Right=mat(K,b,1-a,1-z,1-s,L7,False,J,v,u,D0,Da,E0,Ed,dp)
    assert Left and Right
    assert all(det3([row[:3] for row in t[0][:3]])!=0 for t in [Left,Right])
    X=K.gen();Y=1-X
    lc,rc=[cofactors(K,F[0]) for F in [Left,Right]]
    assert any(x!=0 for x in lc) and any(x!=0 for x in rc)
    assert all(x!=0 for x in [lc[3],lc[4],rc[3],rc[4]])
    Q=sum((x*q for x,q in zip(lc,Left[1])),K([0]))
    QR=sum((x*q(Y) for x,q in zip(rc,Right[1])),K([0]))
    assert not Q.is_zero() and not QR.is_zero()
    kk,rr=divmod(QR,Q);assert kk.degree()==0 and not kk.is_zero() and rr.is_zero()
    LP,RP=inv_shape(K,a,(l0,l1),Q),inv_shape(K,b,(r0,r1),Q(Y))
    Lp,tR0=interpret(K,a,LP),interpret(K,b,RP)
    assert Lp is not None and tR0 is not None
    tL,PL=Lp;tR,PR=tR0
    PR=PR(Y)
    assert all(t!=0 for t in [Q(0),Q(1),Q(s),Q(z),PL(s),PL(z),PR(s),PR(z),PL(a/2),PR(1-b/2)])
    kap=PL(z)/PR(z)
    assert Q(a/2)==PL(a/2)*a*a/8 and Q(1-b/2)==PR(1-b/2)*b*b/8
    assert PL==kap*PR
    B0L=X*(X-a)*(X-a/2)+tL*(X-a/2)*(a*l0-(l0-l1)*X)
    B0R=Y*(Y-b)*(Y-b/2)+tR*(Y-b/2)*(b*r0-(r0-r1)*Y)
    LL=LP[3]+(LP[2]/tL)*X;LR=RP[3]+(RP[2]/tR)*Y
    fL=X**2*(a-X)/a; fR=Y**2*(X-d)/b
    assert Q-PL*fL==LL*B0L and Q-PR*fR==LR*B0R
    XL=B0L(0)*LL; XR=B0R(1)*LR
    assert XL==Q(0)-(Q(0)+l0*Q(a)/l1)*X/a
    assert XR==Q(1)-(Q(1)+r0*Q(d)/r1)*Y/b
    assert XL(z)*XR(z)!=0
    return Q,PL,kap,XL,XR,B0L,B0R,LL,LR,(a,b,d,s,z,J/(u*v),I1-s*I0),(l0,l1,r0,r1)

def M_at(K,A):
    return K([sum((A[j]/(j-k) for j in range(k+1,A.degree()+1)),K([0])[0]) for k in range(A.degree())])
def normalized_hull(K,Q,P,XL,w):
    X=K.gen()
    A=XL
    N=Q-P*X**2*(w-X)/w
    assert A[0]==Q(0)!=0 and N[0]==Q(0)
    rr=[K([1])[0]]
    for i in range(1,4):
        rr.append((N[i]-A[1]*rr[-1])/A[0])
    H=K(rr)
    assert H.degree()==3 and A*H==N
    return H
def bilateral(K,fit):
    Q,P,kap,XL,XR,BL,BR,LL,LR,(a,b,d,s,z,rho,I),(l0,l1,r0,r1)=fit
    X=K.gen();Y=1-X;O=X*(X-1)*(X-a)*(X-d)
    fvL=X*X*(a-X)/a; fvR=Y*Y*(X-d)/(b*kap)
    ZL=normalized_hull(K,Q,P,XL,a)
    ZR=normalized_hull(K,Q(Y),P(Y)/kap,XR(Y),b)(Y)
    assert ZL==BL/BL(0) and ZR==BR/BR(1)
    A=XL*XR
    HH=(A(z)/P(z)*(X-s)-A(s)/P(s)*(X-z))/(z-s)
    la=A[2]-P[1]*HH[1]
    assert A-P*HH==la*(X-s)*(X-z)
    Ga=I*Q(z)/(a*b*kap*A(z))
    MR=M_at(K,O*Q)
    B=Q*(fvL+fvR)-P*fvL*fvR+ZL*ZR*HH
    Ds=-BL*BR*(X-s)*(X-z)
    ka=La0=BL(0)*BR(1)
    assert P*B-Q*Q==la/ka*Ds
    ans=[]
    for x,f,c,U,Zo,Fo in [(a,-a*a/2,-l1/l0,XL,ZR,fvR),
                            (d,-b*b/(2*kap),-r1/r0,XR,ZL,fvL)]:
        assert x!=s
        T0=Q(x)-f*P(x)
        Tu=U(x)*(Fo(x)-f)+HH(x)*Zo(x)
        assert c*Tu==B(x)-f*Q(x)
        W=(x-s)*MR(x)-rho*Q(s)
        l=f*c*Tu*W
        r=Ga*la*(x-s)*x*(x-1)*T0
        ans.append([int(t) for t in [l,r,l-r,x,f,c,T0,Tu,W,Ga,la]])
    return ans
class QQPoly:
   def __call__(self,arg):return flint.fmpq_poly(arg)
   def gen(self):return flint.fmpq_poly([0,1])
QQP=QQPoly()

def raw_plateau(K,a,b):
    data,dp,beta,u,L9=measure(K,a,b)
    a,b,d,s,z,v,J,_,_,R9,D0,Da,E0,Ed,H,C1,C2,I0,I1,I2=data
    l0,l1=dp(D0,R9),dp(Da,R9)
    L7=[l0*q-l1*x for x,q in zip(D0,Da)]
    r0,r1=dp(L7,E0),dp(L7,Ed)
    Lm=mat(K,a,d,s,s,R9,True,J,v,u,D0,Da,E0,Ed,dp)
    ll=cofactors(K,Lm[0])
    Q=sum((x*q for x,q in zip(ll,Lm[1])),K([0]))
    tL,P=interpret(K,a,inv_shape(K,a,(l0,l1),Q))
    X=K.gen();Y=1-X
    kap=b*b*P(1-b/2)/(8*Q(1-b/2))
    lft=Q(0)-(Q(0)+l0*Q(a)/l1)*X/a
    rgt=Q(1)-(Q(1)+r0*Q(d)/r1)*Y/b
    def tri(AA,ZZ):
      assert AA[0]==ZZ[0]!=0
      ll=[K([1])[0]]
      for i in range(1,4):ll.append((ZZ[i]-AA[1]*ll[-1])/AA[0])
      return K(ll)
    fL=X*X*(a-X)/a;fR=Y*Y*(X-d)/(b*kap)
    GfL=tri(lft,Q-P*fL)
    GfR=tri(rgt(Y),(Q-P*fR)(Y))(Y)
    AA=lft*rgt
    B=(AA(z)/P(z)*(X-s)-AA(s)/P(s)*(X-z))/(z-s)
    la=AA[2]-P[1]*B[1]
    Gam=(I1-s*I0)*Q(z)/(a*b*kap*AA(z))
    rho=J/(u*v)
    O=X*(X-1)*(X-a)*(X-d)
    M=M_at(K,O*Q)
    vals=[]
    for x,f,c,U,Gother,Fo in [(a,-a*a/2,-l1/l0,lft,GfR,fR),(d,-b*b/(2*kap),-r1/r0,rgt,GfL,fL)]:
       T0=Q(x)-f*P(x)
       T1=U(x)*(Fo(x)-f)+B(x)*Gother(x)
       vals.append(f*c*T1*((x-s)*M(x)-rho*Q(s))-Gam*la*(x-s)*x*(x-1)*T0)
    return vals

def arithmetic_point(p,a0,b0,Pi,expect):
    K,a,b,red,ev,sp=residue(p,a0,b0)
    va=list(map(int,raw_plateau(K,a,b)))
    assert va==expect
    raw=lambda aa,bb:raw_plateau(QQP,F(aa),F(bb))
    m0=raw(a0,b0)
    dx=[red((u-v)/p) for u,v in zip(raw(a0+p,b0),m0)]
    dy=[red((u-v)/p) for u,v in zip(raw(a0,b0+p),m0)]
    assert [int(red(f)) for f in m0]==va
    pp=[ev(Pi.derivative(i)) for i in range(2)]
    det=[pp[0]*y-pp[1]*x for x,y in zip(dx,dy)]
    print('independence place',p,a0,b0,'marks',va,'grad Pi',list(map(int,pp)),
       'grad marks',[(int(x),int(y)) for x,y in zip(dx,dy)],'Jacobian',list(map(int,det)),flush=True)
    return list(map(int,det))


# All exact small width projections. The two-variable norms are bounded
# integer CRT for one degree-four (respectively degree-two) b-polynomial.
import multiprocessing as mp
import sys
import native_resultant as nt
B0s=B1s=None

def mod_result_one(p):
    return p,nt.native_eval_interpolate(B0s,B1s,p)

def endpoint_norm(A,B,de,np,mb,nb,workers):
    global B0s,B1s
    U,V=map(primitive_dict,(A,B))
    B0s,B1s=map(nt.as_arrays,(U,V))
    m,n=A.degrees()[1],B.degrees()[1]
    D=A.degrees()[0]*n+B.degrees()[0]*m
    bound=sum(abs(x) for x in U.values())**n*sum(abs(x) for x in V.values())**m
    assert bound.bit_length()==nb
    p0=1152921504606847009
    assert nt.native_eval_interpolate(B0s,B1s,p0)==nt.mpoly_result(U,V,p0)
    ps=[]
    for p in count((1<<60)+39,2):
        if flint.fmpz(p).is_prime():ps.append(p)
        if len(ps)>=np+12:break
    M=1;acc=[0]*(D+1);i=0;tt=monotonic()
    with mp.get_context('fork').Pool(workers) as pool:
       for p,v in pool.imap(mod_result_one,ps):
          if v is None:continue
          assert len(v)<=D+1
          inv=pow(M,-1,p)
          acc=[c+M*((((v[k] if k<len(v) else 0)-c)*inv)%p) for k,c in enumerate(acc)]
          M*=p;i+=1
          if M>2*bound:break
          if monotonic()-tt>100:raise TimeoutError('small endpoint CRT incomplete')
    assert i==np and M.bit_length()==mb and M>2*bound
    vv=[u-M if 2*u>M else u for u in acc]
    assert all(abs(u)<=bound for u in vv)
    G0=flint.fmpz_poly(vv)
    assert G0.degree()==de
    print('exact endpoint-clock norm',de,i,mb,nb,'degree bound',D,flush=True)
    return G0.factor()[1]

def mono0(f):
    return monic(qp([int(x) for x in f.coeffs()]))
def plateau_endpoint_axes(Pi,G,qs,ws):
    H,C1,C2,U,S,BN,alpha,beta,zD,zN,*_=ws
    Q=sum((toC(q)*s**i for i,q in enumerate(qs)),zero)
    for right in (False,True):
       x=1-bb if right else aa
       Wopp=s*(s-1)*(s-(a if right else d))
       WN=alpha*BN*S*(x*H-C2)*dcol(it(Wopp*Q))+H**3*U*beta*fs(Q,C2,H,4)
       i=1 if right else 0
       L,R=axis(Pi,i),axis(WN,i)
       gh=monic(L.gcd(R))
       if right:
          assert [L.degree(),R.degree(),gh.degree()]==[109,71,2]
          assert gh==qp([280,-924,825])/825
          assert (axis(G[9],i)%gh).is_zero()
       else:
          assert [L.degree(),R.degree(),gh.degree()]==[107,69,0]
       print('exact opposite endpoint plateau slice',i,L.degree(),R.degree(),gh,flush=True)

def z_fibre(ZZ,Pi,F0,G,key,n,d0,p=None,a0=None,da=None,dr=None,dp0=None):
    T=mono0(F0);bs,ev,gcd=number_field(T)
    Z=bs(ZZ)
    assert len(Z)-1==d0
    drops=[]
    if key is not None:
       Z,drops=powerset_saturate(Z,bs(G[key]),T,gcd)
    assert drops==[1]*n
    if p is None:
       assert len(Z)==1 and Z[0]!=0
       print('all exact guard roots',F0.degree(),key,drops,flush=True)
       return
    assert good_A(T,p,a0)==da and len(Z)-1==dr
    K=flint.fmpz_mod_poly_ctx(p)
    aR=K([a0])[0]
    A,B=[cf_spec(k,K,aR,p) for k in (Z,bs(Pi))]
    assert (A.degree(),B.degree())==(dr,dp0) and A.gcd(B)==K([1])
    print('whole exact endpoint-clock fibre unit',F0.degree(),key,drops,(p,a0,da),d0,dr,dp0,flush=True)

def endpoint_clock_fibres(ZZ,Pi,E,G,A,R,side,fac):
    facd=[v for v,m in fac]
    if side==0:
       assert [(x.degree(),m) for x,m in fac]==[(1,16),(4,1),(44,1),(404,1),(4,4),(12,7),(4,8),(8,32)]
       assert list(facd[0].coeffs())==[0,1]
       small=[(1,9,1,4,19,15,10,3,107),(4,None,0,3,23,4,18,3,103),
              (5,5,1,4,17,12,12,3,104),(6,1,1,4,19,16,14,3,107),(7,3,1,4,19,13,4,3,107)]
       i,j,GUARD=2,3,A
       pp,aa0,bb0,df,db,Tpdeg=(17,3,14,5,11,272)
       qq,ca,cb,da,db2,marker=(29,11,21,3,1,[0,14])
    else:
       assert [(x.degree(),m) for x,m in fac]==[(56,1),(238,1),(4,4),(12,7),(8,32)]
       small=[(2,1,1,2,17,16,14,1,107),(3,5,1,2,17,12,12,1,104),(4,3,2,2)]
       i,j,GUARD=0,1,R
       pp,aa0,bb0,df,db,Tpdeg=(29,6,11,4,14,124)
       qq,ca,cb,da,db2,marker=(23,22,8,3,8,[1,14])
    for x,*data in small:z_fibre(ZZ,Pi,facd[x],G,*data)
    res=dv(ZZ.resultant(GUARD,'b'))
    assert res.degree()==Tpdeg
    fi=mono0(facd[i])
    assert (res%fi).is_zero() and good_A(fi,pp,aa0)==df
    K,aP,bP,red,ev,spec=residue(pp,aa0,bb0)
    Z0,P0,U0=map(spec,(ZZ,Pi,GUARD))
    assert Z0.degree()==ZZ.degrees()[1] and int(Z0.derivative()(bP))==db!=0
    assert Z0.gcd(P0)==Z0.gcd(U0)==K([-bb0,1])
    print('exact fixed loss via unique endpoint-clock lift',facd[i].degree(),Tpdeg,
          (pp,aa0,bb0,df,db),flush=True)
    fj=mono0(facd[j])
    assert good_A(fj,qq,ca)==da
    K,aP,bP,red,ev,spec=residue(qq,ca,cb)
    Z0,P0=map(spec,(ZZ,Pi))
    assert Z0.degree()==ZZ.degrees()[1] and int(Z0.derivative()(bP))==db2!=0
    assert Z0.gcd(P0)==K([-cb,1])
    assert all(ev(g)!=0 for g in G+E+[A,R])
    F1=fit_actual(K,aP,bP)
    assert F1[9][4]==side
    Ms=bilateral(K,F1)
    assert [r[2] for r in Ms]==marker
    print('actual plateau terminal on whole endpoint-clock factor',facd[j].degree(),(qq,ca,cb,da,db2),Ms,flush=True)

def run_equal(Pi,E,G,A,R):
    N=axis(Pi,2)
    fs0=N.factor()[1]
    assert N.degree()==218 and len(fs0)==1 and fs0[0][1]==1
    F0=monic(fs0[0][0])
    assert good_A(F0,17,7)==10
    K,aa0,bb0,red,ev,spec=residue(17,7,7)
    assert ev(Pi)==0 and all(ev(g)!=0 for g in G+E+[A,R])
    V=bilateral(K,fit_actual(K,aa0,bb0))
    assert [x[2] for x in V]==[5,2]
    print('sole irreducible equal width 218, actual regular pair marks',V,flush=True)

def run_independence(Pi,E,G,A,R):
    for x,expect,jacs in [((29,8,5),[0,4],[1,5]),((29,28,12),[15,0],[1,16])]:
       K,aa0,bb0,red,ev,spec=residue(*x)
       assert ev(Pi)==0 and all(ev(g)!=0 for g in G+E+[A,R])
       Ms=bilateral(K,fit_actual(K,aa0,bb0))
       assert all(row[6]!=0 and row[7]!=0 and row[10]!=0 for row in Ms)
       assert [m[2] for m in Ms]==expect
       assert arithmetic_point(*x,Pi,expect)==jacs

def at_axis(f,axis,value):
    d={}
    for (i,j),v in f.to_dict().items():
       k,l=(i,j) if axis==0 else (j,i)
       d[l]=d.get(l,0)+value**k*v
    return qp([d.get(k,0) for k in range(max(d,default=-1)+1)])

def cofactor_basepoint_system():
    FL,EL,G=left_mask()
    FR,ER,G2=nonshared()
    assert EL==ER and G==G2
    H,C1,C2,U,S,BN,al,be,zD,zN,TL,TR,l0,r0,l1,r1,*_=pair_width()
    M,gM=moment_minors(H,C2,U,S,BN,al,be)
    OL,gOL=row_temporal_left(H,C2,TL,l0,l1)
    OR,gOR=row_temporal_right(zD,zN,TR,r0,r1)
    QL,gL=shape_row(OL,M)
    QR,gR=shape_row(OR,M)
    assert not QL[0].is_zero() and not QR[0].is_zero()
    scalar=QL[0]//QR[0]
    assert scalar.total_degree()==0 and not scalar.is_zero()
    assert all(x==scalar*y for x,y in zip(QL,QR))
    assert gM.degrees()==(1,3) and gOL.degrees()==(4,5) and gOR.degrees()==(7,14)
    assert gL.degrees()==(39,34) and gR.degrees()==(33,32)
    known=G+EL+[FL,FR]
    assert gcdgeo(gL,known).total_degree()==gcdgeo(gR,known).total_degree()==0
    Qb0,Qb1=[gcdgeo(q,G) for q in (QR[0],sum(QR,zero0))]
    assert Qb0.degrees()==(20,18) and Qb1.degrees()==(22,22)
    assert Qb0.gcd(Qb1).total_degree()==0
    r0=A_polys(Qb0);gA=r0[0]
    for z0 in r0[1:]:gA=gA.gcd(z0)
    assert gA.degree()==0
    print('both affine masks must be common primitive shape basepoints',gL.degrees(),gR.degrees(),flush=True)
    return QR,Qb0,Qb1,G,EL,FL,FR

def base_fibre(F0,A,B,qs,G,p,a0,da,d0,d1,k,n,reported):
    T=mono0(F0)
    bs,ev,gg=number_field(T)
    left=bs(A)
    assert len(left)-1==d0 and good_A(T,p,a0)==da
    steps=[]
    if k is not None:left,steps=powerset_saturate(left,bs(G[k]),T,gg)
    assert len(left)-1==d1 and steps==[1]*n
    K=flint.fmpz_mod_poly_ctx(p);a=K([a0])[0]
    l,*rs=[cf_spec(q,K,a,p) for q in [left,bs(B),*[bs(q) for q in qs]]]
    assert list(map(lambda x:x.degree(),[l,*rs]))==reported and l.degree()==d1
    g=l
    for r in rs:g=g.gcd(r)
    assert g==K([1])
    print('exact whole basepoint fibre unit',F0.degree(),(p,a0,da),d0,d1,k,steps,flush=True)

def base_repeat(F0,A,B,qs,G,k,P,Q,p,a0,da):
    T=mono0(F0)
    bs,ev,gg=number_field(T)
    rr=find_guard_root(T,P,Q)
    assert rr is not None and ev(G[k],rr).is_zero()
    n,AA=saturate_linear(A,T,rr)
    assert n==1 and len(AA)-1==17 and good_A(T,p,a0)==da
    K=flint.fmpz_mod_poly_ctx(p);a=K([a0])[0]
    l,*rs=[cf_spec(q,K,a,p) for q in [AA,bs(B),*[bs(q) for q in qs]]]
    assert l.degree()==17
    g=l
    for r in rs:g=g.gcd(r)
    assert g==K([1])
    print('reconstructed exact basepoint guard, remaining whole unit',F0.degree(),k,(p,a0,da),flush=True)

def full_basepoint(qs,A,B,G,workers):
    ff=endpoint_norm(A,B,832,71,4261,4257,workers)
    assert [(x.degree(),m) for x,m in ff]==[(1,8),(4,1),(8,1),(12,1),(12,1),(20,1),(48,1),
                    (60,1),(328,1),(2,2),(4,2),(12,2),(2,4),(8,36)]
    fa=[f for f,m in ff]
    assert list(fa[0].coeffs())==[0,1]
    table=[
      (1,23,4,18,17,17,None,0,[17,21,31,31,31,31,31]),
      (2,19,12,7,18,17,3,1,[17,22,32,32,32,32,32]),
      (3,37,7,30,18,17,4,1,[17,22,32,32,32,32,32]),
      (4,17,6,7,18,17,8,1,[17,22,32,32,32,32,32]),
      (8,17,11,10,18,18,None,0,[18,22,32,32,31,32,32]),
      (9,17,7,9,17,17,None,0,[17,20,29,29,29,29,29]),
      (10,37,36,31,18,17,1,1,[17,22,32,32,32,32,32]),
      (11,37,3,21,18,17,5,1,[17,22,32,32,32,32,32]),
      (12,19,7,2,18,17,1,1,[17,22,32,32,32,32,32]),
      (13,17,8,16,18,12,3,6,[12,21,31,31,31,31,31]),
    ]
    for i,*params in table:base_fibre(fa[i],A,B,qs,G,*params)
    base_repeat(fa[5],A,B,qs,G,6,G[6],G[11],29,25,22)
    base_repeat(fa[7],A,B,qs,G,16,compact_Z(),G[16],17,10,6)
    W=endpoint_norm(A,G[21],597,53,3181,3155,workers)
    T=mono0(fa[6])
    assert any(mono0(f)==T for f,m in W)
    assert good_A(T,19,4)==3
    K,x,y,red,ev,spec=residue(19,4,9)
    aa,bb,rr=map(spec,(A,B,G[21]))
    assert aa.degree()==18 and int(aa.derivative()(y))==15
    assert aa.gcd(bb)==aa.gcd(rr)==K([-9,1])
    print('degree48 whole simple basepoint fibre forces original r1=0',19,4,9,flush=True)
    print('all 14 exact raw-affine basepoint projection factors excluded',flush=True)

def half_slices(qs,Pi,E,G,FL,FR):
    H,C1,C2,U,S,BN,al,be,zD,zN,*_=pair_width()
    guards=G+E+[FL,FR,gcdgeo(qs[0],G),gcdgeo(sum(qs,zero0),G),
         aa+bb-2,aa+2*bb-2,2*aa+bb-2,aa-bb,aa-1,bb-1,zN,zD-zN]
    for i,de,wit,da,values in [(0,107,(43,2,21),35,[29,0]),(1,111,(37,6,2),7,[8,20])]:
       T=at_axis(Pi,i,2)
       qq=T.factor()[1]
       assert T.degree()==de and len(qq)==1 and qq[0][1]==1
       K,a,b,red,ev,spec=residue(*wit)
       assert good_A(monic(qq[0][0]),wit[0],wit[2-i])==da
       assert ev(Pi)==0 and all(ev(g)!=0 for g in guards)
       tmp=fit_actual(K,a,b)
       M=bilateral(K,tmp)
       assert [k[2] for k in M]==values
       print('entire half-clock opposite endpoint slice excluded',i,de,wit,da,M,flush=True)


def fixed_width_affine_tests(K,fit):
    # No cubic hull or third-pool read in the two C-values or tests.
    Q,P,kap,XL,XR,BL,BR,LL,LR,(a,b,d,s,z,rho,I),(l0,l1,r0,r1)=fit
    X=K.gen(); Y=1-X
    fl=X**2*(a-X)/a
    fr=Y**2*(X-d)/(b*kap)
    O=X*(X-1)*(X-a)*(X-d)
    T=M_at(K,O*Q)
    A=XL*XR
    Ga=I*Q(z)/(a*b*kap*A(z))
    U=(A(z)/P(z)*(X-s)-A(s)/P(s)*(X-z))/(z-s)
    lmb=A[2]-P[1]*U[1]
    assert lmb!=0
    choices=[]
    marker=bilateral(K,fit)
    for i,(x,f,cc,Of,Xo) in enumerate([
         (a,-a*a/2,-l1/l0,fr,XR),(d,-b*b/(2*kap),-r1/r0,fl,XL)]):
        W=(x-s)*T(x)-rho*Q(s)
        D=Q(x)-f*P(x)
        assert W!=0 and D!=0 and Xo(x)!=0
        Gx=Ga*(x-s)*x*(x-1)*Xo(x)/(f*cc*W)-(x-s)*(x-z)*(Of(x)-f)/D
        assert lmb*f*cc*W*D*(U(x)/lmb-Gx)==Xo(x)*marker[i][2]
        choices.append(Gx)
    CC=(choices[0]*(X-d)+choices[1]*(a-X))/(a-d)
    k1=A(z)*P(s)*CC(s)-A(s)*P(z)*CC(z)
    k2=A[2]*P(z)*CC(z)-A(z)*(1+P[1]*CC[1])
    return list(map(int,[*choices,CC(s),CC(z),CC[1],k1,k2]))

def line_test_witnesses(Pi,G,E,FL,FR):
    values=[]
    for p,a0,b0 in [(29,8,5),(29,28,12)]:
        K,aa0,bb0,red,ev,spec=residue(p,a0,b0)
        assert ev(Pi)==0 and all(ev(g)!=0 for g in G+E+[FL,FR])
        X=fixed_width_affine_tests(K,fit_actual(K,aa0,bb0))
        assert X[-2:]!=[0,0]
        print('root-and-hull-free width ray and leading tests',(p,a0,b0),X,flush=True)
        values.append(X)
    return values

if __name__=='__main__':
    import argparse
    sys.set_int_max_str_digits(100000)
    parser=argparse.ArgumentParser()
    parser.add_argument('--workers',type=int,default=2)
    args=parser.parse_args()
    assert 1<=args.workers<=3
    now=monotonic()
    qq,Q0poly,Q1poly,guards0,End0,Left0,Right0=cofactor_basepoint_system()
    full_basepoint(qq,Q0poly,Q1poly,guards0,args.workers)
    Pi=exact_first_mark()
    half_slices(qq,Pi,End0,guards0,Left0,Right0)
    line_test_witnesses(Pi,guards0,End0,Left0,Right0)
    print('full exact raw-affine and half-endpoint replay; seconds %.3f'%(monotonic()-now),flush=True)
