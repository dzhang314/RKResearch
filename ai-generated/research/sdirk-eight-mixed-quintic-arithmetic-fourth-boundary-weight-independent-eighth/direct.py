"""Literal cubic-Legendre rank profile with true fifth taps at trial amplitudes."""
from fourthbound import *
from importlib.util import spec_from_file_location,module_from_spec
from fourth_receipts import finish
sp=spec_from_file_location('pivot_independent',Path(__file__).resolve().parent.parent/'sdirk-eight-mixed-quintic-arithmetic-fifth-legendre-pivot-weight-independent-eighth'/'direct.py');pp=module_from_spec(sp);sp.loader.exec_module(pp);di=pp.di
def build(p,v,g):
 us=sorted(int(a) for a,e in NP([2,-1,-4,1],p).roots());u=us[0];iv=lambda a:pow(int(a)%p,-1,p);A,B=(2+2*v)%p,(3+4*v)%p;ha=(A-1)*iv(2)%p;m=(1+6*v)*iv(2)%p;hb=(B-1-m)*iv(2)%p;x=(1-g)%p;c=(x-g*u)%p
 L=NP([iv(70),-2*iv(7),9*iv(7),-2,1],p);M=NP([-iv(20),3*iv(5),-3*iv(2),1],p);H=NP([A*B,-A-B-A*B,1+(A+B)*iv(2),-iv(3)],p)*iv(-4*iv(3)+2*(A+B)-2*A*B)
 line=lambda P:interp((A,B),(int(P(g*A))*iv(ha),int(P(g*B))*iv(hb)),p);l,lm=map(line,(L,M));ss=[];ds=[];vs=[]
 for s in range(p):
  if len({g*A%p,g*B%p,g*s%p,x,c})!=5:continue
  hs=int(H(s));d=(int(L(g*s))-hs*int(l(s)))*iv((s-A)*(s-B))%p;ws=(int(M(g*s))-hs*int(lm(s)))*iv((s-A)*(s-B))%p
  if not d or not hs:continue
  ys=[];qy=[];ry=[]
  for y in range(p):
   if g*y%p in (g*A%p,g*B%p,g*s%p,x,c):continue
   _,q,m5,j,d0,hs0=di.vectors(p,v,u,g,s,y,True);assert d0==d and hs0==hs;wy=(j*int(M(g*y))-m5*int(lm(y)))*iv((y-A)*(y-B))%p;ys.append(y);qy.append(q);ry.append((m5*ws-hs*wy)%p)
   if len(ys)==7:break
  a=di.gh.ip(ys,qy,2,p);b=di.gh.ip(ys,ry,4,p);ss.append(s);ds.append(d);vs.append(di.gh.fixed(a,b,2,4,p))
  if len(ss)==20:break
 return di.gh.ip(ss,ds,2,p),di.gh.ip(ss,vs,16,p)
if __name__=='__main__':
 local(di.gh.planes,build);finish();print('independent six-suffix physical clock sections and rank profiles, 20 fourths x seven literal fifth-tap experiments per profile',flush=True)
