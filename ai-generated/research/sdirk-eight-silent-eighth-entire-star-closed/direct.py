"""Direct 1783 reassembly and complete physical pencil gcd, without importing the symbolic elimination."""
import sys
from pathlib import Path
from importlib.util import spec_from_file_location,module_from_spec
sys.dont_write_bytecode=True
root=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(root/'sdirk-eight-silent-eighth-star-monic-nodal-component'))
ss=spec_from_file_location('physicalM',root/'sdirk-eight-silent-eighth-star-monic-nodal-component'/'direct.py')
phy=module_from_spec(ss);ss.loader.exec_module(phy)
from flint import nmod_mpoly_ctx,nmod_poly,fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx
from hashlib import sha256
from itertools import combinations
p=phy.p;P=phy.P;Z=phy.Z;ph=phy.ph;iv=ph.iv
X=nmod_mpoly_ctx.get(('g','s','z'),p);g,s,z=X.gens();one=X.constant(1);zero=X.constant(0)
un=lambda p0:P([p0.to_dict().get((i,0,0),0) for i in range(p0.degrees()[0]+1)])
lift=lambda q:X.from_dict({(i,0,0):int(c) for i,c in enumerate(q.coeffs())})
m0=lambda f:f*iv(int(f.leading_coefficient()))
def cf(f,axis,j):
 return X.from_dict({tuple(0 if k==axis else v for k,v in enumerate(ex)):int(a) for ex,a in f.to_dict().items() if ex[axis]==j})
def lc(f,i):return un(cf(f,i,f.degrees()[i]))
def fields(mp):
 for v,n in mp.factor()[1]:
  assert n==1
  k=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,v.coeffs()))),var='a',fq_type='FQ_NMOD')
  yield v,k,fq_default_poly_ctx(k)
def crt(xs):
 h=P([0]);m=P([1])
 for f,r in xs:
  d,a,b=m.xgcd(f);assert d==1
  h+=m*((r-h)*a%f);m*=f
 return h
def evalG(f,k,K):
 return K([k(list(map(int,un(cf(f,1,i)).coeffs()))) for i in range(f.degrees()[1]+1)])
def scof(b,sv,G):
 q=zero
 for i in reversed(range(b.degrees()[1]+1)):
  q=(q*sv+cf(b,1,i))%G
  if i==b.degrees()[1]:res=q
  elif i:res=res*s+q
 assert not q;return res
def verify(tag,a,b):
 b=b%a;d,f,h=a.xgcd(b);assert d==1 and f*a+h*b==1
 dig=sha256((';'.join(','.join(str(int(x)) for x in q.coeffs()) for q in (a,b,f,h))).encode()).hexdigest()
 print('direct',p,tag,'degree',a.degree(),b.degree(),'digest',dig,flush=True)
def panel():
 xs=[];sample=[]
 for gg in range(1,p):
  if len({gg*ph.A%p,gg*ph.B%p,(1-gg)%p,(1-gg*(1+ph.u))%p})!=4:continue
  ys,rr=phy.prev.setup(lambda s0:phy.point(gg,s0),50)
  cols=[phy.prev.checked(ys,[q[0] for q in rr],21)]
  cols += [phy.prev.checked(ys,[int(q[k][r]) for q in rr],d) for k,n,d in [(1,1,38),(2,2,46)] for r in range(n+1)]
  cols += [phy.prev.checked(ys,[phy.prev.point(gg,v)[0] for v in ys],15)]
  cols += [phy.prev.checked(ys,[int(q[k][r]) for q in rr],23) for k,n in [(3,3),(4,4)] for r in range(n+1)]
  xs.append(gg);sample.append(cols)
  if len(xs)==52:break
 out=[];off=0
 for ng,ns,nz in [(44,21,0),(38,38,1),(49,46,2),(31,15,0),(30,23,3),(29,23,4)]:
  ds={}
  for j in range(nz+1):
   for l in range(ns+1):
    f=phy.prev.checked(xs,[int(q[off+j][l]) for q in sample],ng)
    for i,v in enumerate(f.coeffs()):ds[i,l,j]=int(v)
  f=X.from_dict(ds);assert f.degrees()==(ng,ns,nz);out.append(f);off+=nz+1
 return out
def det(a,b,c):return sum((a[i]*(b[(i+1)%3]*c[(i+2)%3]-b[(i+2)%3]*c[(i+1)%3]) for i in range(3)),zero)
def run():
 J,A0,V0,N,T3,T4=panel();Sh=zero
 for j,k,l,a,b in phy.small:Sh+=(a*iv(b)*pow(ph.u,j,p)%p)*g**k*s**l
 B,r=divmod(N,Sh);assert not r
 Qz=A0.resultant(V0,2);Qy=T3.resultant(T4,2)
 H=un(B.resultant(J,1));L0=lc(B,1);R=un(B.resultant(Qz,1))*L0**(122-Qz.degrees()[1]);L=un(B.resultant(Qy,1))*L0**(161-Qy.degrees()[1])
 assert H.degree()==990;G=m0(H.gcd(R).gcd(L));assert G.degree()==135
 a,b=ph.A,ph.B;q4=g*s;y=(3*s-1)*iv(2);q5=g*y;x=1-g;c=x-g*ph.u
 l4=lambda v:v**4-2*v**3+9*iv(7)*v**2-2*iv(7)*v+iv(70)
 l3=lambda v:v**3-3*iv(2)*v**2+3*iv(5)*v-iv(20)
 hh=(6-18*s+9*s**2-s**3)*iv(8);lin=lambda v:((b-v)*l4(g*a)*iv(ph.ha)+(v-a)*l4(g*b)*iv(ph.hb))*iv(b-a)
 D,r=divmod(l4(q4)-lin(s)*hh,(s-a)*(s-b));assert not r
 E=4*D*(5-s)*iv(3)+lin(y)
 F=lambda v:[v*l4(v),-l4(v),l3(v)]
 hq,r=divmod(det(F(g*a),F(g*b),F(q4)),ph.t*g**3*(s-a)*(s-b));assert not r
 hy,r=divmod(det(F(g*a),F(g*b),F(q5)),ph.t*g**3*(y-a)*(y-b));assert not r
 f39=m0(un(hq.resultant(E,1)));u54=un(hq.resultant(hy,1))
 co=G
 while not co%Z:co=co//Z
 f30=m0(co.gcd(u54));G12=m0(P([-7066,3628485,-324201870,11820557415,-210938582520,1903133680200,-7555368571200,-1420892247600,114343443244800,-366454531296000,464608472832000,-250673784480000,47409207552000]))
 lhat=lambda e:((g*b-e)*l4(g*a)*iv(ph.ha)+(e-g*a)*l4(g*b)*iv(ph.hb))*iv(b-a)
 f9=m0(un((1+2*ph.u-ph.u**2)*lhat(c)*l4(x)-2*lhat(x)*l4(c)))
 f4=m0(P([1,-20,180,-840,1680]));known=Z**28*f39*f30*G12*f9**2*f4**2
 assert known==G;print('direct entire 135-degree physical-constraint gcd equals stated product, coefficient by coefficient',flush=True)
 for tag,g1,ff,gg in [('slope39',f39,hq,E),('fourhead30',f30,hq,hy),('fourth12',G12,hh,B)]:
  xs=[]
  for md,k,K in fields(g1):
   h=evalG(ff,k,K).gcd(evalG(gg,k,K));assert h.degree()==1
   val=-h[0]/h[1];xs.append((md,P(val.to_list())))
  sg=lift(crt(xs));gg0=lift(g1);C=scof(B,sg,gg0);verify(tag,g1,un(C.resultant(J,1)))
  # In place of a copy of the static cross, test actual uniqueness at zero ratio
  # using the two genuinely signed terminal minors after division by their known common z.
  if tag=='fourhead30':
   def evs(v):
    q=zero
    for j in reversed(range(v.degrees()[1]+1)):q=(q*sg+cf(v,1,j))%gg0
    return q
   ff=evs(T3);gg=evs(T4);assert not cf(ff,2,0) and not cf(gg,2,0)
   ff=ff//z;gg=gg//z
   rr=un(ff.resultant(gg,2));print('direct alternative two raw ratio cofactors gcd with full 30-field',g1.gcd(rr).degree(),flush=True)
   assert g1.gcd(rr)==1
 g9=lift(f9);d=D%g9;lc0=lc(d,1);q0,ivlc,_=lc0.xgcd(f9);assert q0==1;d=d*lift(ivlc)%g9
 vv=B%g9;C=zero
 while vv and vv.degrees()[1]>=2:
  j=vv.degrees()[1];v=cf(vv,1,j)*s**(j-2);C+=v;vv=(vv-v*d)%g9
 assert not vv
 P0=(J+Qz)%g9;verify('affine9',f9,un(C.resultant(P0,1))*lc(C,1)**(122-P0.degrees()[1]))
 g4=lift(f4);bb=B%g4;jj=J%g4;assert(bb.degrees()[1],jj.degrees()[1])==(11,20);verify('infinity4',f4,un(bb.resultant(jj,1)))
 print('Complete direct physical panel: 52 diagonals x 50 fourth pegs with held-out tests; no characteristic-zero result inferred from an absent Fp point.')
if __name__=='__main__':run()
