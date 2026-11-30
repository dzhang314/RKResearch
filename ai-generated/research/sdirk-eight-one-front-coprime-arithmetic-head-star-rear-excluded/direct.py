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
 C=nmod_mpoly_ctx.get(('y','s','g'),p);y,s,g=C.gens();one=C.constant(1);zero=one-1;iv=lambda z:pow(int(z)%p,-1,p);k2=iv(2);k3=iv(3);k4=iv(4);A=(2+2*v)%p;B=(3+4*v)%p;m=(1+6*v)*k2%p;ha=(A-1)*k2%p;hb=(B-1-m)*k2%p;a,h=(A,ha) if slot==0 else (B,hb);L=[1,-20,90,-140,70];leg=lambda z:hor(L,z)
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
 for ss,yy,gg in ((22,79,7),(93,212,41),(58,31,39)):assert tuple(int(z(yy,ss,gg)) for z in (tau,ah,K))==trials(ss,yy,gg)
 def div(z,d):q,r=divmod(z,d);assert not r;return q
 q0=div(g*(s*hs(s)*leg(g*a)-a*h*leg(g*s)),s-a);q1=div(h*leg(g*s)-hs(s)*leg(g*a),s-a);q=lambda z:q0+q1*z;x=1-g;t=1-2*g
 def letter(u):
  c=x-g*u;d=x-g*(2-u);k=1+2*u-u*u;return ((2-u)*leg(c)*q(d)*q(x)-u*leg(d)*q(c)*q(x)+2*(u-1)*k*leg(x)*q(c)*q(d))*iv(u*(u-1)*(u-2))
 f3,f4=letter(3),letter(4);lc=(f4-f3)*iv(5);n=4*lc-f3;d=div(lc,g*g);qt=q(t);qx=q(x);even=odd=zero
 for j,c in enumerate(L):
  for i in range(j+1):
   if i%2==0:even+=int(c)*comb(j,i)*t**(j-i)*n**(i//2)*d**(2-i//2)
   else:odd+=int(c)*comb(j,i)*t**(j-i)*n**(i//2)*d**(1-i//2)
 us=d*qt**2-q1*q1*n;mid=even*qt-n*odd*q1;rx=(2*g*g*d-n)*leg(x)*us;rm=g*g*qx*mid
 ml=nmod_poly(L,p);ml=ml/ml.leading_coefficient();nodes=sorted(int(z) for z,j in ml.roots());assert len(nodes)==4;W=nmod_poly([sum(int(ml[j])*iv(j-i) for j in range(i+1,5)) for i in range(4)],p)
 gs=[prod([z-g*a,z-g*s,z-g*y,z-x,d*(z-t)**2-n],start=one) for z in nodes];F=zero
 for i,z in enumerate(nodes):F+=((z-t)*rx+(x-z)*rm)*q(z)**2*iv(int(W(z))*int(ml.derivative()(z)))*prod([t for j,t in enumerate(gs) if j!=i],start=one)
 def coeff(P,i,j):return C.from_dict({tuple(0 if k==i else t for k,t in enumerate(m)):w for m,w in P.to_dict().items() if m[i]==j})
 N=det([[coeff(z,0,i) for i in range(4)] for z in (tau,ah,K,F)]);D=tau.resultant(ah,0);pole=sum((w*(-q0)**i*q1**(4-i) for i,w in enumerate(L)),zero);guards=[g,hs(s),s-A,s-B,leg(g*a),leg(g*s),q1,pole,qx,leg(x)]
 def cut(P):
  for z in guards:
   while (a:=P.gcd(z)).total_degree()>0:P=P//a
  return P
 D,N=cut(D),cut(N);assert D.degrees()[1:]==(7,12) and N.degrees()[1:]==(19,53);warp=lambda z:z.compose(y,s-5*g,g);D,N,tau,ah,K,F,q0,q1,n,d,pole=map(warp,(D,N,tau,ah,K,F,q0,q1,n,d,pole));C2=nmod_mpoly_ctx.get(('s','g'),p);pr=lambda z:C2.from_dict({(s,g):int(w) for (y,s,g),w in z.to_dict().items()});dd,nn=pr(D),pr(N);rr=dd.resultant(nn,1);ds=rr.to_dict();P=nmod_poly([int(ds.get((i,0),0)) for i in range(rr.degrees()[0]+1)],p);return [D,N,tau,ah,K,F,q0,q1,n,d,pole],P,nodes,hs,(A,B,m,ha,hb)
def pack(f,p):
 cs=f.to_dict();ls=[[[] for i in range(f.degrees()[2]+1)] for j in range(f.degrees()[0]+1)]
 for (j,i,k),b in cs.items():
  while len(ls[j][k])<=i:ls[j][k].append(0)
  ls[j][k][i]=int(b)
 return [[nmod_poly(z,p) for z in row] for row in ls]
def run(p,v,slot):
 pol,P,els,hf,ds=source(p,v,slot);D,N,T,A,Kc,F,qp0,qp1,pn,pd,pU=[pack(z,p) for z in pol];total=Counter()
 for ft,m in P.factor()[1]:
  k=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,ft.coeffs()))));Q=fq_default_poly_ctx(k);Z=Q.gen();ss=k.gen() if ft.degree()>1 else k(-int(ft[0]));o=k(0);oo=k(1);aa,bb,mm,ha,hb=map(k,ds);act,ht=(aa,ha) if not slot else (bb,hb)
  lift=lambda h:[[k([int(w) for w in (a%ft).coeffs()]) for a in row] for row in h];ep,np=Q(lift(D)[0]),Q(lift(N)[0]);de=ep.gcd(np);assert de.degree()==1;g=-de[0]/de[1];at=lambda h:Q([Q(row)(g) for row in lift(h)]);gp=at(pU)[0]
  if gp.is_zero():total['pole']+=ft.degree();continue
  fs=[at(q) for q in (T,A,Kc,F)];common=fs[0]
  for t in fs[1:]:common=common.gcd(t)
  if common.degree()==0:total['no literal fifth']+=ft.degree();continue
  assert common.degree()==1;y=-common[0]/common[1];q0,q1,n,d=[at(q)[0] for q in (qp0,qp1,pn,pd)];om=n/d;s=ss-5*g;x=1-g;t=1-2*g;L=Q([1,-20,90,-140,70]);ml=L/L[4];W=Q([sum(ml[j]/(j-i) for j in range(i+1,5)) for i in range(4)]);q=lambda z:q0+q1*z;D6=(Z-g*act)*(Z-g*s)*(Z-g*y)*(Z-x)*((Z-t)**2-om)
  E0=L(t)+L.derivative().derivative()(t)*om/2+70*om**2;E1=L.derivative()(t)+L.derivative().derivative().derivative()(t)*om/6;m0=(q(t)*E0-q1*om*E1)/(q(t)**2-q1*q1*om);rho=lambda z:(z-t)*(2-om/g**2)*L(x)/q(x)+(x-z)*m0;vals=[]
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
 print('independent tilted fourth clock, direct three fifth taps, four Gauss Cramer and 5x5 sixth',p,v,slot,P.degree(),sorted(total.items()),flush=True)
if __name__=='__main__':
 for p,vs in ((30119,(4375,25744)),(30137,(8208,21929))):
  for v in vs:
   for slot in (0,1):run(p,v,slot)
