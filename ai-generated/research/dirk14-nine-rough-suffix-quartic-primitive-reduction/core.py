"""Polynomial calculation at the isolated intrinsic scale; only the arithmetic and Legendre specifications of the pinned seed are used."""
import os,sys,hashlib
from pathlib import Path
base=Path(os.environ.get('RK_RESEARCH_DIR',Path(__file__).resolve().parent.parent))
pre=base/'dirk14-reverse-matched-fourteen-real-sites'
assert hashlib.sha256((pre/'SHA256SUMS').read_bytes()).hexdigest()=='59ded56fec2173bbf5f90a7497f488d90918408ac7d41cb13e3f3dd684bf1c10'
for row in (pre/'SHA256SUMS').read_text().splitlines():
 d,f=row.split();assert hashlib.sha256((pre/f).read_bytes()).hexdigest()==d
sys.path.insert(0,str(pre))
import arithmetic as ar
from arithmetic import *
from seed import leg
from types import SimpleNamespace
from itertools import combinations
ar.width=7
def comp(q,p):
 r=[]
 for z in q[::-1]:r=add(mul(r,p)if r else [],[z])
 return r
def card(p):return p.coeffs()
def sub(p,q):return add(p,q,-1)
def poly(q):return P([z.v if isinstance(z,D)else z for z in q])
def Tpure(sc):
 t=card(leg[8]);a,b=lin([[leg[6](Z),leg[7](Z)],[pp(card(leg[6]),sc),pp(card(leg[7]),sc)]],[-pp(t,Z),-pp(t,sc)])
 return add(add(t,scale(card(leg[6]),a)),scale(card(leg[7]),b))
def rest(p,m):
 return sub(p,mul(m,divmon(p,m)))
def anchorx(q,sc):
 a,b=lin([[pp(card(leg[6]),x),pp(card(leg[7]),x)]for x in(D(Z),sc)],[-pp(q,x)for x in(D(Z),sc)])
 return add(add(q,scale(card(leg[6]),a)),scale(card(leg[7]),b))
def intrinsic(xx):
 sc=xx[0];rt=xx[1:];T=Tpure(sc);m0,m1=rt[3],rt[0];M4=hull([D(Z),sc,m0,m1]);au=[rt[j]for j in(1,2,4,5)];Km=hull(au);K=divmon(T,M4)
 Kp=comp(K,[O,-O]);IK=comp(prim(Kp),[O,-O])
 H0=[sum((T[j]/(j-i)for j in range(i+1,len(T))),D(Z))for i in range(len(T)-1)]
 gamma=fit(au,[pp(H0,r)*pp(IK,r)for r in au])
 rems=[rest([D(Z)]*j+gamma,Km)for j in range(3)]
 def cf(p,j):return p[j]if len(p)>j else D(Z)
 J2=lin([[cf(rems[i],j)for i in (0,1)]for j in(2,3)],[-cf(rems[2],j)for j in(2,3)])+[D(O)]
 pol=mul(M4,J2);U=anchorx(prim(pol),sc);eq=[pp(T,r)for r in rt]+[pp(U,m0)]
 SD=SimpleNamespace(s=sc,T=T,Ty=comp(T,[O,-O]),Ky=Kp,IK=IK,K=K,Km=Km,H0=H0,gamma=gamma,M4=M4,m0=m0,m1=m1,measure=[D(Z),sc,m0,m1],unused=au,U=U,J2=J2,rs=rt)
 return eq,SD

def evaluate(xs,der):
 xx=[D(t,[O if i==j else Z for j in range(7)]if der else None)for i,t in enumerate(xs)];return intrinsic(xx)
def ej(xs):
 rs,_=evaluate(xs,True);return M([[q.v]for q in rs]),M([dm(q)for q in rs])
center=[A(v).mid()for v in ('.8843790964710773','.05574403772868027','.17880923286687098','.35043707866803187','.544807635666958','.7323834145528862','.977317873200338')]
for _ in range(9):
 r,J=ej(center);delta=sole(J,[v[0]for v in r.tolist()]);center=[(t-z).mid()for t,z in zip(center,delta)]
rad=A('1e-140');box=[v+A(0,rad)for v in center];res,J=ej(center);_,jb=ej(box);iv=J.inv()
mv=max(abs(v[0]).upper()for v in (iv*res).tolist());lip=max(sum((abs(z).upper()for z in row),Z)for row in (M([[int(i==j)for j in range(7)]for i in range(7)])-iv*jb).tolist())
assert mv+lip*rad<rad
_,sd=evaluate(box,False);s=box[0];T,M4m,Km,K,gamma,IK,J2,H0,U=map(poly,(sd.T,sd.M4,sd.Km,sd.K,sd.gamma,sd.IK,sd.J2,sd.H0,sd.U))
unused=[z.v for z in sd.unused];D0=X*(X-s)
def Tfun(p):return divmod(gamma*p,Km)[0]
def anchored(z):
 a,b=sole(M([[leg[6](t),leg[7](t)]for t in(Z,s)]),[-z(Z),-z(s)]);return z+a*leg[6]+b*leg[7]
def results(m0,m1):
 pairs=[];uu=[]
 for j in range(5):
  v=X**j;q=Tfun(v);pairs.append([v(m0),v(m1),q(m0),q(m1)]);uu.append(anchored((D0*v).integral())(m0))
 coeff=sole(M(pairs[:4]),uu[:4]);g=-coeff[1]/nz(coeff[3]);assert 0 in dot(coeff,pairs[4])-uu[4]
 m2=(X-m0)*(X-m1);tex=[];aa=[];bb=[]
 for j in range(5):
  v=X**j;q=Tfun(v);tex.append([q(m0),-v(m0),q(m1)-g*v(m1)])
  zz=divmod(anchored((D0*v).integral()),D0)[0];www=divmod(zz,m2)[0]
  moment=sum((gamma(t)*www(t)/nz(Km.derivative()(t))for t in unused),Z)
  aa.append(moment-g*zz(m1)/(m1-m0));bb.append(-zz(m0)/(m0-m1))
 minors=[]
 for idx in combinations(range(5),3):
  def det(v):return M([[tex[j][0]+tex[j][1]*v,tex[j][2],aa[j]+bb[j]*v]for j in idx]).det()
  z,p,n=det(Z),det(O),det(-O);minors.append(P([z,(p-n)/2,(p+n)/2-z]))
 return g,minors
def resultant(q,r):
 return M([[q[0],q[1],q[2],Z],[Z,q[0],q[1],q[2]],[r[0],r[1],r[2],Z],[Z,r[0],r[1],r[2]]]).det()
