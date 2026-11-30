"""Independent raw fifth slopes and illustrative rational cancellation controls, including four silent/ordinary matches."""
from repeated import *
from fractions import Fraction as Frac
from math import prod as prodR
from importlib.util import spec_from_file_location,module_from_spec
raw=Path(__file__).resolve().parent.parent/'sdirk-eight-undetected-five-active-silent-fifth-eighth/direct.py';sp=spec_from_file_location('physical_fifth',raw);L=module_from_spec(sp);sp.loader.exec_module(L)
from flint import fq_default_ctx,fq_default_poly_ctx
def data(fr,p,v,s0):
 K=fq_default_ctx(p,1);W=fq_default_poly_ctx(K);x=W.gen();o=K(0);one=K(1);A,B=K(2+2*v),K(2-2*v if fr=='star' else 3+4*v);s=K(s0);m=o if fr=='star' else K(1+6*v)/2;ha,hb=(A-1)/2,(B-1-m)/2;nd=[A,B,s];hs=[ha,hb,o];E2=(s-A)*(s-B);X1=L.ips(x,nd[:2],[one,(hb+m*ha)/hb]);X2=L.ips(x,nd[:2],[(A**3-A**4/4+2*ha)/ha,(B**3-B**4/4+2*hb+m*A**3)/hb]);a4,t4=L.literal(K,x,nd[:2],hs[:2],s,o)
 def slopes(g,e):
  L4=lambda z:L.leg(g*z)[0];ell=L.ips(x,nd[:2],[L4(A)/ha,L4(B)/hb]);d=L4(s)/E2
  def read(h):
   a,t=L.literal(K,x,nd,hs,e,h);return [d*(w-l(e)*h)-w4*(L4(e)-ell(e)*h)/E2 for w,l,w4 in ((a,X1,a4),(t,X2,t4))]
  r0,r1=read(o),read(one);ret=[a-b for a,b in zip(r1,r0)];he=hs[nd.index(e)];assert all((a+he*b).is_zero() for a,b in zip(r0,ret));return ret
 F=Field(fr);E,G=geometry(fr)[0][:2]
 def red(q):
  w=W.zero()
  for (i,u,k,r,j,y),a in q.to_dict().items():assert u==r==y==0;w+=int(a.p)*pow(int(a.q),-1,p)*K(v)**i*K(s0)**j*x**k
  return w
 for e,sym in zip(nd,(F.o[0],F.o[1],ss)):
  vals=[slopes(K(k),e) for k in range(7)];f=[L.ips(x,[K(k) for k in range(5)],[z[j] for z in vals[:5]]) for j in range(2)];assert all(f[j](K(k))==vals[k][j] for j in range(2) for k in (5,6));assert all(a==red(F.red(Az(b,5,sym))) for a,b in zip(f,(E,G))) and f[0].gcd(f[1]).degree()==0
 print('raw original fifth slopes from direct three-tap rows at all three duplicate clocks',fr,p,v,s0,flush=True)
def rational():
 e=list(map(Frac,(0,1,2,3)));nd=lambda x:prodR(x-k for k in e if k!=x)
 for n in range(5):
  if n==3:continue
  r=e[:n]+list(map(Frac,range(7,7+5-n)));om=lambda x:prodR(x-k for k in r);T=lambda x:(prodR(x-k for k in e[:n]) if n<3 else Frac(0));he=[Frac(j+2) if a in r else om(a)/T(a) for j,a in enumerate(e)];ws=[1/(h*nd(a)) for a,h in zip(e,he)];card=lambda i,t:prodR((t-k)/(r[i]-k) for j,k in enumerate(r) if j!=i);wo=[-sum(w*card(i,a) for w,a in zip(ws,e)) for i in range(5)]
  assert all(sum(w*a**j for w,a in zip(ws+wo,e+r))==0 for j in range(6));assert all(sum(w*h*a**j for w,h,a in zip(ws,he,e))==0 for j in range(3)) and all(T(a)*h==om(a) for a,h in zip(e,he))
  if n==4:assert all(wo[j]==-ws[j]!=0 for j in range(4)) and wo[4]==0
  print('rational scalar cancellation control, matches',n,'not a tableau',flush=True)
if __name__=='__main__':
 for p,vs in ((20353,(2922,17431)),(28921,(6095,22826))):
  for v,fr in itertools.product(vs,('star','arithmetic')):
   for s,e in sorted((int(s),int(e)) for s,e in monic4fr(p,v,fr).roots()):assert e==1;data(fr,p,v,s)
 rational()
