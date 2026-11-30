"""Independent three literal fifth-tap solves, four Legendre evaluations, fourth-coordinate projection, Cramer and sixth five-by-five rank."""
from flint import nmod_poly,nmod_mpoly_ctx,fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx
from itertools import combinations,product
from math import prod,comb
from collections import Counter
def hor(C,z):
 t=z*0
 for a in list(C)[::-1]:t=t*z+a
 return t
def det(M):
 if len(M)==1:return M[0][0]
 return sum(((-1)**j*w*det([r[:j]+r[j+1:] for r in M[1:]]) for j,w in enumerate(M[0])),M[0][0]*0)
def source(p,v,slot):
 C=nmod_mpoly_ctx.get(('u','y','s','g'),p);u,y,s,g=C.gens();one=C.constant(1);zero=one-1;iv=lambda z:pow(int(z)%p,-1,p);k2=iv(2);k3=iv(3);k4=iv(4);A=(2+2*v)%p;B=(3+4*v)%p;m=(1+6*v)*k2%p;ha=(A-1)*k2%p;hb=(B-1-m)*k2%p;a,h=(A,ha) if slot==0 else (B,hb);L=[1,-20,90,-140,70];leg=lambda z:hor(L,z)
 def hs(z):return -(z**3*k3-z*z-(A+B)*(z*z*k2-z)+A*B*(z-1))*iv(-4*k3+2*(A+B)-2*A*B)
 def moments(z,r):return [z-1-2*r,z*z*k2-z-2*r,z**3*k3-z*z-4*k3*r]
 def trials(ss,yy,gg):
  si=hs(ss)%p;delta=si*(ss-a)%p;xm=moments(ss,si);va=(B*xm[0]-xm[1])*iv(B-A)%p;vb=(xm[0]-va)%p;rt=ss**3-ss**4*k4+2*si+va*A**3+vb*B**3;ra=si+va*ha+vb*hb;at=a**3-a**4*k4+2*h+(m*A**3 if slot else 0);av=h+(m*ha if slot else 0);T=delta*at*iv(h)+(rt-at*si*iv(h))*(yy-a);V=delta*av*iv(h)+(ra-av*si*iv(h))*(yy-a)
  def S(j):
   M=moments(yy,j);xs=[A,B,ss];ws=[]
   for i,z in enumerate(xs):
    rr,tt=[u for t,u in enumerate(xs) if t!=i];ws.append((M[2]-(rr+tt)*M[1]+rr*tt*M[0])*iv((z-rr)*(z-tt))%p)
   return (delta*(yy**3-yy**4*k4+2*j+sum(z**3*c for z,c in zip(xs,ws)))-T*j)%p,(delta*(j+sum(z*c for z,c in zip((ha,hb,si),ws)))-V*j)%p
  t0,a0=S(0);t1,a1=S(1);kt=(t0*a1-a0*t1)*iv(si*(ss-a)**2*(yy-a)*(yy-ss))%p
  den=(ss-yy)*si*leg(gg*a)+(yy-a)*h*leg(gg*ss);num=si*h*(ss-a)*leg(gg*yy);D0=delta*(yy-a)*(yy-ss)%p
  return ((t0*den+(t1-t0)*num)*iv(D0))%p,((a0*den+(a1-a0)*num)*iv(D0))%p,kt
 SS=[i for i in range(40,90) if (i-A)*(i-B)*hs(i)%p][:5];YY=[i for i in range(110,140) if (i-a)%p][:4];GG=list(range(13,18));B0=lambda z,G:[prod(((z-t)*iv(i-t) for t in G if t!=i),start=one) for i in G];sb,yb,gb=B0(s,SS),B0(y,YY),B0(g,GG);tau=ah=K=zero
 for i,z1 in enumerate(SS):
  for j,z2 in enumerate(YY):
   for k,z3 in enumerate(GG):
    f,vv,kk=trials(z1,z2,z3);val=sb[i]*yb[j];tau+=f*val*gb[k];ah+=vv*val*gb[k]
    if k==0:K+=kk*val
 for ss,yy,gg in ((22,79,7),(93,212,41),(58,31,39)):assert tuple(int(z(0,yy,ss,gg)) for z in (tau,ah,K))==trials(ss,yy,gg)
 def div(z,d):q,r=divmod(z,d);assert not r;return q
 q0=div(g*(s*hs(s)*leg(g*a)-a*h*leg(g*s)),s-a);q1=div(h*leg(g*s)-hs(s)*leg(g*a),s-a);q=lambda z:q0+q1*z;x=1-g;t=1-2*g
 c=x-g*u;d=x-2*g*u;k=1+2*u-u*u;H=-2+u+4*u*u-u**3;J=4*u**3-12*u*u+3*u+2
 T=div(H*leg(d)*q(c)*q(x)+2*J*leg(c)*q(d)*q(x)-k*J*leg(x)*q(c)*q(d),u*u)
 ml=nmod_poly(L,p);ml=ml/ml.leading_coefficient();nodes=sorted(int(z) for z,e in ml.roots());assert len(nodes)==4;W=nmod_poly([sum(int(ml[j])*iv(j-i) for j in range(i+1,5)) for i in range(4)],p);gs=[prod([z-t for t in (g*a,g*s,g*y,x,c,d)],start=one) for z in nodes];F=zero
 for i,z in enumerate(nodes):
  rho=(z-c)*k*leg(x)*q(c)+(x-z)*leg(c)*q(x);F+=rho*q(z)**2*iv(int(W(z))*int(ml.derivative()(z)))*prod([t for j,t in enumerate(gs) if j!=i],start=one)
 F=div(div(F,u),leg(x))
 def coeff(P,i,j):return C.from_dict({tuple(0 if k==i else t for k,t in enumerate(m)):w for m,w in P.to_dict().items() if m[i]==j})
 N=det([[coeff(z,1,i) for i in range(4)] for z in (tau,ah,K,F)]);D=tau.resultant(ah,1);pole=sum((w*(-q0)**i*q1**(4-i) for i,w in enumerate(L)),zero);guards=[g,hs(s),s-A,s-B,leg(g*a),leg(g*s),q1,pole,q(x),leg(x)]
 def cut(P):
  for z in guards:
   while (a:=P.gcd(z)).total_degree()>0:P=P//a
  return P
 D,N=cut(D),cut(N);R=T.resultant(N,0);R=cut(R);assert D.degrees()==(0,0,7,12) and N.degrees()==(9,0,13,34) and R.degrees()==(0,0,77,207);warp=lambda z:z.compose(u,y,s-5*g,g);D,R,tau,ah,K,F,q0,q1,T,pole=map(warp,(D,R,tau,ah,K,F,q0,q1,T,pole));C2=nmod_mpoly_ctx.get(('s','g'),p);pr=lambda z:C2.from_dict({(s,g):int(w) for (u,y,s,g),w in z.to_dict().items()});ds=pr(D).resultant(pr(R),1);dc=ds.to_dict();P=nmod_poly([int(dc.get((i,0),0)) for i in range(ds.degrees()[0]+1)],p);return [D,R,tau,ah,K,F,q0,q1,T,pole],P,nodes,hs,(A,B,m,ha,hb)
def pack(f,p):
 blocks={}
 for (u,y,s,g),w in f.to_dict().items():
  a=blocks.setdefault((int(u),int(y),int(g)),[])
  while len(a)<=s:a.append(0)
  a[s]=int(w)
 return {key:nmod_poly(a,p) for key,a in blocks.items()}
def fres(A,B):
 k=A.context().base_field();m=A.degree();n=B.degree()
 if m<0 or n<0:return k(0)
 if n==0:return B[0]**m
 if m<n:return (-1)**(m*n)*fres(B,A)
 r=A%B
 return k(0) if r.is_zero() else (-1)**(m*n)*B[n]**(m-r.degree())*fres(B,r)
def run(p,v,slot):
 pol,P,els,hf,ds=source(p,v,slot);D,N,T,A,Kc,F,qp0,qp1,rt,pU=[pack(z,p) for z in pol];total=Counter()
 for ft,m in P.factor()[1]:
  k=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,ft.coeffs()))));Q=fq_default_poly_ctx(k);Z=Q.gen();ss=k.gen() if ft.degree()>1 else k(-int(ft[0]));o=k(0);oo=k(1);aa,bb,mm,ha,hb=map(k,ds);act,ht=(aa,ha) if not slot else (bb,hb)
  def lift(b):return {(i,j,t):k([int(w) for w in (P0%ft).coeffs()]) for (i,j,t),P0 in b.items()}
  rg=lambda P:Q([P.get((0,0,i),o) for i in range(1+max(t for u,y,t in P))]);ep,np=map(lambda a:rg(lift(a)),(D,N));de=ep.gcd(np);dd=de//de.gcd(de.derivative());assert dd.degree()==1;g=-dd[0]/dd[1]
  def at(h):
   out={}
   for (i,j,t),w in lift(h).items():out[i,j]=out.get((i,j),o)+w*g**t
   return out
  uy=lambda z,c:Q([sum((w*c**j for (a,j),w in z.items() if a==i),o) for i in range(1+max(a for a,j in z))]);yy=lambda z:Q([z.get((0,i),o) for i in range(1+max(j for a,j in z))]);gp=at(pU)[0,0]
  if gp.is_zero():total['pole']+=ft.degree();continue
  fs=[yy(at(z)) for z in (T,A,Kc)];common=fs[0].gcd(fs[1]).gcd(fs[2]);assert common.degree() in (1,2);T0=uy(at(rt),o);G0=at(F);assert T0.degree()==5
  if common.degree()==2:
   # Interpolate in y at a disjoint negative grid and retain both geometric fifths.
   zz=list(map(k,range(-20,-4)));vv=[]
   for z in zz:
    f0=uy(G0,z);vv.append(o if f0.is_zero() else fres(T0,f0)*T0[5]**(9-f0.degree()))
   ry=sum((w*prod([(Z-t)/(z-t) for t in zz if t!=z],start=Q([1])) for z,w in zip(zz,vv)),Q([]));assert ry.degree()==15 and ry.gcd(common)==1;total['both fifths fail actual rear']+=ft.degree();continue
  y=-common[0]/common[1];F0=uy(G0,y);gu=T0.gcd(F0)
  if gu.degree()==0:total['no rear gap']+=ft.degree();continue
  assert gu.degree()==1;u=-gu[0]/gu[1];q0,q1=[at(z)[0,0] for z in (qp0,qp1)];s=ss-5*g;x=1-g;c=x-g*u;d=x-2*g*u;ku=1+2*u-u*u;H=-2+u+4*u*u-u**3;J=4*u**3-12*u*u+3*u+2;L=Q([1,-20,90,-140,70]);ml=L/L[4];W=Q([sum(ml[j]/(j-i) for j in range(i+1,5)) for i in range(4)]);q=lambda z:q0+q1*z;hh=lambda z:L(z)/q(z);assert (H*hh(d)+2*J*hh(c)-ku*J*hh(x)).is_zero();rho=lambda z:(z-c)*ku*hh(x)+(x-z)*hh(c);D6=(Z-g*act)*(Z-g*s)*(Z-g*y)*(Z-x)*(Z-c)*(Z-d);vals=[]
  for z in map(k,els):vals.append([D6(z),z*D6(z),-rho(z)*q(z)**2/W(z),-z*z*D6(z)])
  U=None
  for ix in combinations(range(4),3):
   rs=[vals[j] for j in ix];d0=det([r[:3] for r in rs])
   if d0.is_zero():continue
   so=[det([[r[-1] if j==i else r[j] for j in range(3)] for r in rs])/d0 for i in range(3)];assert all(sum((x*z for x,z in zip(r[:3],so)),o)==r[3] for r in vals);U=so[0]+so[1]*g*Z+g*g*Z*Z;break
  assert U is not None;hs=ht*q(g*act)*L(g*s)/(L(g*act)*q(g*s));hy=ht*q(g*act)*L(g*y)/(L(g*act)*q(g*y));assert hs==hf(s);m0=s-1-2*hs;m1=s*s/2-s-2*hs;va=(bb*m0-m1)/(bb-aa);vb=m0-va;rs=s**3-s**4/4+2*hs+va*aa**3+vb*bb**3;av=hs+va*ha+vb*hb;qt=(act**3-act**4/4+2*ht+(mm*aa**3 if slot else 0))/ht;qa=(hb+mm*ha)/hb if slot else oo;delta=hs*(s-act);xx=[aa,bb,s,y];hh=[ha,hb,hs,hy];hc=ht*q(g*act)/L(g*act)
  def actual(z):
   qq=q(g*z);wh=hc*L(g*z);at=delta*qt+(rs-qt*hs)*(z-act);aa0=delta*qa+(av-qa*hs)*(z-act);vec=[delta*(qq*(z-1)-2*wh),delta*(qq*(z*z/2-z)-2*wh),delta*(qq*(z**3/3-z*z)-4*wh/3),delta*qq*(z**4/4-z**3)+(at-2*delta)*wh,(aa0-delta)*wh]
   return det([[w**i for w in xx]+[vec[i]] for i in range(4)]+[hh+[vec[4]]])
  zs=list(map(k,range(11,17)));out=Q([])
  for j,z in enumerate(zs):out+=actual(z)*prod([(Z-w)/(z-w) for i,w in enumerate(zs) if i!=j],start=Q([1]))
  assert all(out(k(i))==actual(k(i)) for i in (41,83)) and out.degree()==5 and out.gcd(U)==1;ng=sum(row[0].is_zero() for row in vals);total['actual sixth, shared Gauss='+str(ng)]+=ft.degree()
 print('independent tilted fourth clock, genuine fifth/arithmetic gap, four Gauss Cramer and five-by-five sixth',p,v,slot,P.degree(),sorted(total.items()),flush=True)
if __name__=='__main__':
 for p,vs in ((30119,(4375,25744)),(30137,(8208,21929))):
  for v in vs:
   for slot in (0,1):run(p,v,slot)
