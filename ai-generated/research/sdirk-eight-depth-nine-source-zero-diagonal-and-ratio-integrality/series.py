"""Hensel series at all resolved Puiseux leaves, substituting the original homogeneous incidence. """
from puiseux import *
def hs(S,K,Y,n):
 # build translation in y at its simple root; v(z)=Y+h.
 _,A=subst(S,Y,K,0);D=K.inv(A[0,1]);h=[K(0)]*(n+1);pp=[[K(0)]*(n+1)for i in range(n+1)];pp[0][0]=K(1)
 for m in range(1,n+1):
  for k in range(2,m+1):pp[k][m]=sum((K.mul(h[j],pp[k-1][m-j])for j in range(1,m-k+2)),K(0))
  rr=sum((K.mul(x,pp[k][m-j])for (j,k),x in A.items()if j<=m and k<=m-j),K(0))
  h[m]=pp[1][m]=-K.mul(rr,D)
 return Jet(0,[Y]+h[1:],n+1)
def evq(q,G,V,U):
 pu=[Jet.mono(0,1),Jet.mono(0,U)];rv=Jet(0,[])
 for i,comp in enumerate(q):
  v=Jet(0,[])
  for z in reversed(comp):
   g=Jet(0,[])
   for a in reversed(list(z)):g=g*G+Jet.mono(0,a)
   v=v*V+g
  rv+=v*pu[i]
 return rv
def make(qs,K,U,ram,vseed,k,Y,B,n):
 Jet.ring=K;Jet.N=n
 vy=hs(B,K,Y,n);v0=sum((Jet.mono(i,q)for i,q in vseed.items()if i<k),Jet(0,[]))+Jet.mono(k,1)*vy
 g=Jet.mono(ram,1);q=[evq(z,g,v0,U)for z in qs];res=at_zero(q,U,v0,g)
 return [(r.lo,r.end,r.a[0]if r.a else None)for r in res]

def at_zero(q,U,V,g):
 # Polynomial incidence using ordinary T+ scaled up by its constant 2u².
 u=Jet.mono(0,U);v=V;one=Jet.mono(0,1);h=s.o.head(g,u);r=s.o.head(g,v);Nh=s.o.N(h,g);Nr=s.o.N(r,g);I=s.o.integral
 def mark(h,a,d):return [d*x-a*(h[i]if i<len(h)else 0)for i,x in enumerate(s.o.C(h))]
 e2=mark(h,q[1],q[0]);r2=mark(r,q[2],q[0]);b=I(Nh,Nr);k=I(s.o.C(Nh),Nr);w=I(s.o.N(Nh,g),Nr);tr=I(s.o.N(Nh,g),r2);tn=I(s.o.N(e2,g),Nr)
 ls=[(g*(1+u),one),(g*(1+2*u),one),(q[1],q[0]),(w*I(s.o.C(Nh),r2)-tr*k,w*I(Nh,r2)-tr*b),(w*I(s.o.C(e2),Nr)-tn*k,w*I(e2,Nr)-tn*b),(q[0]-q[2],q[0])];rho=(tn,q[0]*w)
 bg=1+2*v-v*v;kv=4*v-bg*(2-v);ss=3*v-2;T=[2*ss*(1+v)-2*kv,-2*ss*(2+v)+4*kv,2*ss-kv];t0,t1,t2=T
 DD=[-6*kv-3*bg*t1-2*t2*(bg-1),6*kv-2*t2*(bg+1)];NN=[-6*bg*t0,6*bg*(t0-t1),3*bg*t1-6*bg*t2,2*bg*t2];Tf=[(1+u)*(1+2*u),-2-3*u,1];eps=12*u*u-2;P6=[-6*Tf[0],6*(Tf[0]-Tf[1]),3*Tf[1]-6,2]
 hom=lambda C,n,d:sum(a*n**j*d**(len(C)-1-j)for j,a in enumerate(C))
 def mul(P,n,d):return [(0 if j>=len(P)else -n*P[j])+(0 if j==0 else j*d*P[j-1])for j in range(len(P)+1)]
 mat=[]
 for i,(n,d)in enumerate(ls[:4]):
  P=[one]
  for j,(a,dd)in enumerate(ls[:5]):
   if i!=j:P=mul(P,a,dd)
  a6,d6=ls[5];E=g*d*I(mul(P,a6,d6),r);O=(n*d6-d*a6)*I(s.o.N(P,g),r);y=d-n;dd=g*d
  bet=6*bg*kv*dd*O-hom(DD,y,dd)*E;zz=6*bg*dd*hom(T,y,dd)*O-hom(NN,y,dd)*E;ph=hom(P6,n,dd)
  if i<3:rr=[ph*bet,eps*dd*zz,eps*y*zz]
  else:
   a3,d3=ls[2];ad=g*d3;rn,rd=rho;rr=[(rn*ad*ph-6*rd*(n*ad-a3*dd)*hom(Tf,n,dd))*bet,eps*ad*rn*dd*zz,eps*ad*rn*y*zz]
  mat.append(rr)
 return [s.det(mat[:i]+mat[i+1:])for i in range(4)]
