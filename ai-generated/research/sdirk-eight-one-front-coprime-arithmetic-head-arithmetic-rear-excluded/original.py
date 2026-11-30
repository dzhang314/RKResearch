from geometry import *
from numberfield import *
from flint import fmpq_mpoly_ctx,fmpq,fmpq_poly
from functools import lru_cache
def det(M,can):
 def m(i,j,r,s):return can(M[i][r]*M[j][s]-M[i][s]*M[j][r])
 out=M[0][0]*0
 for i,j in itertools.combinations(range(4),2):
  a,b=[k for k in range(4) if k not in (i,j)];out+=can((-1)**(i+j+1)*m(i,j,0,1)*m(a,b,2,3))
 return can(out)
@lru_cache(None)
def original(slot):
 D,K,T0,T1,A0,A1,ds=h.directfield(False,slot);E,V,_,q0,q1,_,_=h.cc.setup_front(False,slot);a=h.expr(ds[5]);C=fmpq_mpoly_ctx.get(('u','y','g','s','v'));u,Y,g,s,v=C.gens();rel=v*v-fmpq(1,2);can=lambda z:z%rel;one=C.constant(1);zero=one-1
 def cv(z):return C.from_dict({(0,j,k,i,l):w for (j,i,k,n,l),w in z.to_dict().items() if n==0})
 E,V,K,D,qp,q1,a,hs=[cv(z) for z in (E,V,K,D,h.divide(q0,h.s-a),h.divide(q1,h.s-a),a,h.term(ds[-1],h.s))];q0=g*qp;x=1-g;c=x-g*u;d=x-2*g*u;k=1+2*u-u*u;H=-2+u+4*u*u-u**3;J=4*u**3-12*u*u+3*u+2;L=[1,-20,90,-140,70];leg=lambda z:can(poly(L,z));q=lambda z:can(q0+q1*z)
 def div(z,b):
  ct=C.from_dict({m:(-w if m[-1]%2 else w) for m,w in b.to_dict().items()});out,rem=divmod(can(z*ct),can(b*ct));assert not rem and can(out*b)==z;return out
 T=div(can(H*leg(d)*q(c)*q(x)+2*J*leg(c)*q(d)*q(x)-k*J*leg(x)*q(c)*q(d)),u*u)
 ml=fmpq_poly(L)/70;lm=ml.coeffs();W=fmpq_poly([sum(lm[j]/(j-i) for j in range(i+1,5)) for i in range(4)]);_,wi,_=W.xgcd(ml)
 def rem(z):
  z=z.copy()
  for j in range(len(z)-1,3,-1):
   h=z[j]
   for i in range(4):z[j-4+i]-=lm[i]*h
  return [can(z0) for z0 in (z+[zero]*4)[:4]]
 A=can(k*leg(x)*q(c));B=can(leg(c)*q(x));rho=[-c*A+x*B,A-B];G=[one]
 for z in (g*a,g*s,g*Y,x,c,d):G=list(map(can,mul(G,[-z,one])))
 V0=rem(mul(mul(rho,mul([q0,q1],[q0,q1])),list(wi.coeffs())));F=div(div(det([rem([zero]*j+G) for j in range(3)]+[V0],can),u),leg(x));N=det([[coeff(z,1,i) for i in range(4)] for z in (E,V,K,F)],can);assert N.degrees()[:4]==(9,0,42,22)
 U=can(sum((a*(-q0)**i*q1**(4-i) for i,a in enumerate(L)),zero));La,Ls=leg(g*a),leg(g*s);D1=div(U,can(La*Ls))
 for nm,Z,n in [('s-a',s-a,2),('fourth H',hs,1),('opening Gauss',La,1),('fourth Gauss',Ls,1)]:
  for j in range(n):N=div(N,Z)
 C4=fmpq_mpoly_ctx.get(('u','g','s','v'))
 def soft(z):
  assert z.degrees()[1]==0;return C4.from_dict({(u,g,s,v):w for (u,y,g,s,v),w in z.to_dict().items()})
 T,N,D,U,g,qx=map(soft,(T,N,D,U,g,q(x)));assert T.degrees()==(5,14,6,1) and N.degrees()==(9,34,13,1);print('original cubic rows/paid determinant input',slot,T.degrees(),N.degrees(),D.degrees(),flush=True);return T,N,D,U,g,qx
def direct(B,p,sign):
 C=nmod_mpoly_ctx.get(('u','g','s'),p);d={}
 for (j,i,k,v),a in B.items():j0=(j,i,k);d[j0]=(d.get(j0,0)+a*(sign if v else 1))%p
 return C.from_dict(d)
def liftresultant(slot):
 T,F,*_=original(slot);dt,at=base(T);df,af=base(F);bnd=(1<<7)*factorial(14)*sum(map(abs,at.values()))**9*sum(map(abs,af.values()))**5;N=(296+1)*(119+1);a,b=[0]*N,[0]*N;M=1;ps=[]
 for p,w,delta in proth():
  if dt*df%p==0:continue
  rr=[];st=monotonic()
  for sg in (delta,-delta):
   t,f=direct(at,p,sg),direct(af,p,sg);assert t.degrees()[0]==5 and f.degrees()[0]==9;r=t.resultant(f,0);c=r.to_dict();assert r.degrees()[1:]<=(296,119);v=[0]*N
   for (l,i,j),z in c.items():assert l==0 and i<=296 and j<=119;v[120*i+j]=int(z)
   rr.append(v)
  ivm=pow(M,-1,p);i2=pow(2,-1,p);i2d=pow(2*delta,-1,p);v,z=rr
  for i,(z0,z1) in enumerate(zip(v,z)):
   a[i]+=M*((((z0+z1)*i2-a[i])*ivm)%p);b[i]+=M*((((z0-z1)*i2d-b[i])*ivm)%p)
  ps.append((p,w,delta));M*=p
  if M>2*bnd:break
 assert M>2*bnd;out=[];C=fmpz_mpoly_ctx.get(('g','s'))
 for col in (a,b):
  cs=[z if 2*z<=M else z-M for z in col];assert max(map(abs,cs))<=bnd;out.append(C.from_dict({divmod(i,120):z for i,z in enumerate(cs) if z}))
 cont=gcd(int(out[0].content()),int(out[1].content()));A,B=[q//cont for q in out];print('true original bivariate resultant',len(ps),(2*bnd).bit_length(),M.bit_length(),int(cont).bit_length(),A.degrees(),B.degrees(),flush=True)
 return A,B,((2*bnd).bit_length(),ps)
def Kmul(x,y):
 a,b=x;c,d=y;return a*c+2*b*d,a*d+b*c
def prime(x):
 a,b=x;d=gcd(int(a.content()),int(b.content()));return a//d,b//d
def power(x,n):
 if n==0:return x[0]*0+1,x[0]*0
 h=power(x,n//2);v=Kmul(h,h);return Kmul(v,x) if n%2 else v
def mult(*xs):
 q=power(xs[0],0)
 for x in xs:q=Kmul(q,x)
 return q
def divpair(f,h):
 a,b=h;d=a*a-2*b*b;dd=d.content();dv=d//dd;v=Kmul(f,(a,-b));cc=tuple(z//dv for z in v);assert all(c*dv==z for c,z in zip(cc,v));p=prime(cc);assert prime(Kmul(h,p))==prime(f);return p
def project(slot):
 A,B,pr=liftresultant(slot);T,N,D,U,g,qx=original(slot);RR=A,B
 for name,F,e in [('g',g,19),('fourth-pole',U,3),('terminal-denominator',qx,2)]:
  f=pair(F)
  for i in range(e):RR=divpair(RR,f)
  print('original paid inner saturation',slot,name,e,RR[0].degrees(),flush=True)
 assert RR[0].degrees()==RR[1].degrees()==(207,77);E=pair(D);P0,P1,hp=unires(E,RR,'full');J0,J1,hj=unires(E,pair(U),'pole');P,J=(P0,P1),(J0,J1)
 def rad(Z):
  out=Z[0]*Z[0]-2*Z[1]*Z[1];out=out//out.content();f=out//out.gcd(out.derivative());return f if f.leading_coefficient()>0 else -f
 L,M=rad(P),rad(J);U0=L*(M//M.gcd(L));assert U0.gcd(U0.derivative()).degree()==0
 print('original two-slot norm union',slot,L.degree(),M.degree(),U0.degree(),flush=True);return P,J,U0,{'inner':pr,'full':hp,'pole':hj},RR
if __name__=='__main__':
 for slot in (0,1):project(slot)
