from pathlib import Path
from importlib.util import spec_from_file_location,module_from_spec
import os,sys,hashlib
old=Path(__file__).resolve().parent.parent/'dirk14-quadratic-marked-trace-rank-fifteen-order-twelve'
if not old.exists():old=Path(os.environ['RK_RESEARCH_DIR'])/old.name
mf=(old/'SHA256SUMS').read_bytes()
assert hashlib.sha256(mf).hexdigest()=='70a16b2e54b1378e0c0b892d2f605950e28c3706fd9639d7198c7bdec2d064d0'
for line in mf.decode().splitlines():
 hh,fn=line.split();assert hashlib.sha256((old/fn).read_bytes()).hexdigest()==hh
sys.path.insert(0,str(old))
from early import *
import early as sh

co7=cross([q(Z)for q in leg[5:8]],[q(s)for q in leg[5:8]])
T7=sum((a*v for a,v in zip(co7,leg[5:8])),P([]))*(O/co7[-1])
Sd=P(sole(g.vand(g.xr,5),[T7(t)/nz(g.f[i])for i,t in zip(g.ids,g.xr)]))
a5=-11*g.I(divmod(leg[8]*leg[5],T0+T7)[1]);Dd=anchored(a5*leg[5]);Vd=fit_f0(Dd)
def hquot(q):return P([sum((q[j]/(j-i)for j in range(i+1,q.degree()+1)),Z)for i in range(q.degree())])
H_0,H_1=hquot(T0),hquot(T7)
# A dimension-parametric forward dual scalar. Derivatives use the original
# substrate; no numeric finite differences are used for the interval proof.
sh.nvar=26
def inv(a):
 z=O/nz(a.v);return Jet(z,[-d*z*z for d in a.d])
def system2(vals):
 nv=len(vals);qs0=qs
 xs=[Jet(t,[O if i==j else Z for j in range(nv)])for i,t in enumerate(vals)]
 x1,x2,z1,z2,k,lam=xs[:6];ls=xs[6:10];a0,a1,de,th=xs[10:14]
 nr=xs[14:20];tR=xs[20:23];pc=xs[23:]
 # Six free roots of the moving T; zero and s are constant.
 mu,nu=nr[0],nr[3];other=[nr[i]for i in (1,2,4,5)]
 def mf(z):return (z-mu)*(z-nu)*(z-Z)*(z-s)
 def tp(z):return evalP(T0,z)+th*evalP(T7,z)
 def sx(z):return k*(evalP(S1,z)+th*evalP(Sd,z))-evalP(p,z)
 term=Jet(O);ft=de*R(O)+p(O);St=sx(term)
 def ev(z):
  ll=evalP(ls,z)
  return ll,ll*evalP(p,z)+evalP(R,z)*((a0+a1*z)*(z-1)+de*sum(ls,Jet(Z)))
 rez=[ft*(ft+St)-k*tp(term)]
 for tt in other:
  hv=evalP(H_0,tt)+th*evalP(H_1,tt)
  rez.append(ev(tt)[1]*hv+O)
 es=[];os=[]
 for xp,zp in [(x1,z1),(x2,z2)]:
  ll,ff=ev(xp);rez.append(ff-ll*zp)
  rez.append(zp*(zp+sx(xp))-k*tp(xp))
  e=[evalP(q,xp)+zp*evalP(t,xp)for q,t in zip(ps,qs0)]
  j=evalP(D8,xp)+th*evalP(Dd,xp)+zp*(evalP(V8,xp)+th*evalP(Vd,xp))
  out=[evalP(q,xp)+zp*evalP(t,xp)+lam*j*v for q,t,v in zip(UA,UB,bg)]
  es.append(e);os.append(out)
 zz=cr(es[0],os[0]);rez+=zz[1:]+[dd(cr(es[0],es[1]),os[1])]
 f7=ls[3]*p[4]+a1
 uv=(ft+St)*inv(mf(term));topE=f7*uv-k*T0[8]*ls[3];topQ=f7+(k*(S1[4]+th*Sd[4])-p[4]-uv)*ls[3]
 rez.append(lam*D8[8]*topQ-(lam*(V8[4]+th*Vd[4])+O)*topE)
 for t in nr:rez.append(tp(t))
 cols=[]
 for t in tR:
  ll,ff=ev(t);rez.append(ff*(ff+sx(t)*ll)-k*tp(t)*ll*ll)
  hh=tp(t)*inv(mf(t))-tp(term)*inv(mf(term)*ft)*ff*inv(ll)
  yy=term-t;pp=yy*evalP(pc,yy)
  rez.append(pp-hh)
  inte=yy*yy*evalP([pc[j]*(O/(j+2))for j in range(3)],yy)
  cols.append([pp,yy*pp,inte])
 rez.append(dd(cr(cols[0],cols[1]),cols[2]))
 assert len(rez)==nv
 return M([[z.v]for z in rez]),M([z.d for z in rez])
C2=[0.851593489749289,0.8027999862983397,-0.014489561863406766,-0.01609489506625099,-3.4107707571208606e-05,-1.7642858472905662e-05,-23313.79934415689,88753.13653990574,-110559.26539517245,45092.71150037908,67136.64015598898,-83167.31650767475,2.3253410492271978,0.005129741420461574,0.06314689295917641,0.20108028035375647,0.3895656213670345,0.5960799928031973,0.7849533689890942,0.9904819188487002,0.20448656469115567,0.3813742647194852,1.0139029781548299,-2392.597466415386,6838.610081171707,-4823.097885907095]
cen2=[A(str(t)).mid()for t in C2]
for j in range(6):
 rr2,jc=system2(cen2);dx=sole(jc,[z[0]for z in rr2.tolist()]);cen2=[(u-v).mid()for u,v in zip(cen2,dx)]
rad2=A('1e-75');box2=[u+A(0,rad2)for u in cen2]
r2,j2=system2(cen2);_,jb2=system2(box2);iv2=j2.inv();delta2=M([[int(i==j)for j in range(26)]for i in range(26)])-iv2*jb2
e2=max(abs(z[0]).upper()for z in (iv2*r2).tolist());lp=max(sum((abs(z).upper()for z in row),Z).upper()for row in delta2.tolist())
assert e2<A('1.5e-96') and lp<A('4e-59') and e2+lp*rad2<rad2 and A('-5.963e-21')<j2.det()<A('-5.962e-21')
print('26-variable real contraction: radius 1e-75, center displacement <1.5e-96, Lipschitz <4e-59; determinant in (-5.963,-5.962)e-21')
assert A('.0051297414865')<box2[13]<A('.0051297414866')
print('terminal-compatible moving orthogonality parameter in (.0051297414865,.0051297414866)')
