"""Original source-only proof, including every saturated division in the true joint clock algebra."""
from pathlib import Path
import json,os
from math import prod
from flint import nmod_poly as NP
from clockring import field
def run(d,p,gr):
 E,P,g,x,y,G,mod=field(d);u=E(1);gi=g.inverse();v=P([0,1]);j=v*gi-1;h=(1-v)*gi-1
 hx=x*gi-1;hz=hx*3/2;X=(1-y)*gi-1;Z=X*3/2
 # Physical g and (1-g) are not any of the four middle clocks. All these inverses are over the whole true clock quotient.
 mid=[x,(3*x-g)/2,(3*y+g-1)/2,y]
 for q in [g*2-1,X,Z,X-Z,*[a-m for m in mid for a in (g,1-g)]]:q.inverse()
 def n(q):return q.integral()-q*g
 def nf(q,k):
  for _ in range(k):q=n(q)
  return q
 I=lambda q:q.integral()(u)
 t0=(v-x)*nf(P(1),2);L=I(nf(P(1),7));r=(t0-nf(P(1),3)*(I(nf(t0,4))/L))(1-v)
 R=lambda q:I(q*r);Y=nf(P(1),2)*(gi**2);e=(Z*R(Y)-R(j*Y))/(Z-X);f=(R(j*Y)-X*R(Y))/(Z-X)
 e.inverse();f.inverse()
 U=(h*h-2*h-1)*(h-hx)*(h-hz);C=-I(U*(1+2*j-j*j))/2;kn=[P(0),v,2-v,P(X),P(Z)];N=len(kn);MU=[];V=[];D=[];W=[]
 rMom=[R(j**k) for k in range(5)];uMom=[I(U*j**k) for k in range(5)]
 for i,z in enumerate(kn):
  ns=kn[:i]+kn[i+1:];s=[P(1)]
  for a in ns:s=[(-a)*(s[k] if k<len(s) else 0)+(s[k-1] if k>0 else 0) for k in range(1+len(s))]
  MU.append(sum((q*rMom[k] for k,q in enumerate(s)),P()));V.append(sum((q*uMom[k] for k,q in enumerate(s)),P()))
  D.append(prod((z-zz for zz in ns),start=P(1)));hv=gi-2-z;W.append((hv*hv-2*hv-1)*(hv-hx)*(hv-hz))
 # At an actual collision involving either singleton its own true cardinal numerator would have to vanish.
 for i in (3,4):
  for a in (X,2-X) if i==3 else (Z,2-Z):MU[i](a).inverse()
 det=f*MU[3]+e*MU[4];rhs=C*MU[3]*MU[4]-e*MU[4]*V[3]-f*MU[3]*V[4];assert det.degree()==2
 lam=rhs.exact(det);assert lam.degree()<=2
 mv=[q+lam for q in V];ki={}
 for i in (0,3,4):
  q=mv[i].exact(MU[i]);assert q.degree()==0;ki[i]=q.c[0].inverse() # 1/k_i
 va=prod((kn[j]-kn[i] for i in range(N) for j in range(i+1,N)),start=P(1));allA=mv[1]*mv[2];scl=[]
 for i in range(N):
  w=MU[i]*W[i]*ki[i]*allA if i in ki else MU[i]**2*W[i]*mv[3-i]
  scl.append(w*va.exact(D[i]))
 K=[I(j**k*r*r) for k in (0,1)];Q=[(K[k]*va*allA-sum((kn[i]**k*scl[i] for i in range(N)),P())).exact(va) for k in (0,1)]
 assert all(q.degree()==4 for q in Q)
 assert Q[0].gcd(Q[1])==1
 # Work in the complete original exceptional donor quotient E[t]/Delta. For either orientation
 # the five free-mass coefficients are symmetric in the donor pair, hence are explicitly
 # constant modulo its monic quadratic. Verify, rather than assuming, that fact.
 def rem(q):return q.quo(det)[1]
 def ivr(q):
  aa=rem(q);bb=det;u0=P(1);u1=P()
  while bb:
   qq,rr=aa.quo(bb);aa,bb=bb,rr;u0,u1=u1,u0-qq*u1
  assert aa.degree()==0
  return rem(u0*aa.c[0].inverse())
 def pvl(inds):
  v=[P(1)]
  for ii in inds:
   w=rem(V[ii]);v=[rem(w*(v[j] if j<len(v) else 0)+(v[j-1] if j else 0)) for j in range(len(v)+1)]
  return v
 allv=pvl(range(N));exc=[]
 for k in (0,1):
  co=[q*K[k] for q in allv]
  for i in range(N):
   fac=rem(kn[i]**k*W[i]*MU[i]**2*ivr(D[i]))
   for j,q in enumerate(pvl(h for h in range(N) if h!=i)):co[j]=rem(co[j]-q*fac)
  assert all(q.degree()<=0 for q in co)
  exc.append(P([q.c[0] if q else E() for q in co]))
 assert [q.degree() for q in exc]==[5,5] and exc[0].gcd(exc[1])==1
 print('original full degree',d,'clock algebra Euclid: two genuine regular quartics coprime, complete quadratic exceptional donor algebra gives symmetric constant-coefficient free-mass quintics, both coprime')
 def sp(f):return sum(int(c.p)*pow(int(c.q)%p,-1,p)*pow(gr,k,p) for k,c in enumerate(f))%p
 mp=NP([int(c) for c in mod],p);assert mp.degree()==d and int(mp(gr))==0 and int(mp.derivative()(gr))!=0
 Gp=NP(list(map(sp,G)),p);roots=sorted(int(s) for s,m in Gp.roots() if m==1);assert len(roots)==len(G)-1
 out=[]
 for xr in roots:
  ev=lambda a:(sp(a.a)+xr*sp(a.b))%p;pol=lambda a:NP([ev(c) for c in a.c],p);qs=list(map(pol,Q));gd=pol(det)
  assert gd.degree()==2 and all(q.degree()==4 for q in qs) and qs[0].gcd(qs[1]).is_one()
  rt=sorted(int(s) for s,m in gd.roots() if m==1);assert len(rt)==2
  ell=NP([0,1],p);one=NP([1],p);zero=NP([],p);ph=[]
  for a in rt:
   vals=lambda q:[int(pol(v)(a)) for v in q];S=vals(kn);ds=vals(D);mus=vals(MU);vs=vals(V);ws=vals(W);assert all(ds) and len(set(S))==5
   AA=[ell+v for v in vs];F=[]
   for k in (0,1):
    F.append(ev(K[k])*prod(AA,start=one)-sum((S[i]**k*ws[i]*mus[i]**2*pow(ds[i],-1,p)*prod((q for m,q in enumerate(AA) if m!=i),start=one) for i in range(N)),zero))
   assert F==list(map(pol,exc)) and all(q.degree()==5 for q in F) and F[0].gcd(F[1]).is_one()
   ph.append(dict(a=a,F=[list(map(int,q)) for q in F]))
  out.append(dict(d=d,p=p,g=gr,x=xr,y=ev(y),Q=[list(map(int,q)) for q in qs],D=list(map(int,gd)),exception=ph))
  print('field',d,'complete clock phase',p,gr,xr,ev(y),'original exact saturation; two regular quartics coprime; both singular donors',rt,'retain free scalar, both pairs of quintics coprime')
 return out
if __name__=='__main__':
 z=run(7,193,76)+run(28,103,84);j=Path(__file__).with_name('controls.json');s=json.dumps(z,sort_keys=True,separators=(',',':'))+'\n'
 if os.environ.get('RK8_EMIT')=='1':j.write_text(s)
 else:assert j.read_text()==s
