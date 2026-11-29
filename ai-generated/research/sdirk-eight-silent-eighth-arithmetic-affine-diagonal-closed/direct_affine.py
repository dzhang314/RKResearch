"""Independent 1783 ratio-Sylvester derivative on the affine diagonal."""
from pathlib import Path
from importlib.util import spec_from_file_location,module_from_spec
from flint import nmod_mat
from functools import lru_cache
import sys
sys.dont_write_bytecode=True
sp=spec_from_file_location('physical',Path(__file__).resolve().parent.parent/'sdirk-eight-silent-eighth-entire-arithmetic-clock-finite'/'direct.py');ph=module_from_spec(sp);sp.loader.exec_module(ph)
p,t,u,A,B,ha,hb,k,P,iv,H,L4,Z,interp,prod=map(lambda j:getattr(ph,j),('p','t','u','A','B','ha','hb','k','P','iv','H','L4','Z','interp','prod'));g0=684
def line(g):
 a,b=g*A%p,g*B%p
 return interp((A,B),(int(L4(a))*iv(ha),int(L4(b))*iv(hb)))
def pg(g):
 x,c=1-g,1-g-g*u;l=line(g)
 if not g:
  # Evaluate the polynomial g*line(e/g) directly even at the origin.
  Lc=lambda e:(int(l[1])*e)%p
 else:Lc=lambda e:g*int(l(e*iv(g)%p))%p
 return (k*Lc(c)*int(L4(x))-2*Lc(x)*int(L4(c)))%p
P9=interp(list(range(10)),[pg(g) for g in range(10)]);P9*=iv(P9.leading_coefficient());assert int(P9(g0))==0 and int(P9.derivative()(g0))
def dcal(s):
 return (int(L4(g0*s))-int(line(g0)(s))*int(H(s)))*iv((s-A)*(s-B))%p
sslist=[j for j in range(7) if j not in (A,B)];ds=interp(sslist[:3],[dcal(j) for j in sslist[:3]])
assert ds.degree()==2 and all(int(ds(j))==dcal(j) for j in sslist)
ds*=iv(ds.leading_coefficient());C=ph.nmod_mpoly_ctx.get(('s','y','z'),p);S,Y,R=C.gens()
def row(a,b):
 aa=[int(a[j]) for j in range(3,-1,-1)];bb=[int(b[j]) for j in range(4,-1,-1)]
 return [[0]*i+aa+[0]*(3-i) for i in range(4)]+[[0]*i+bb+[0]*(2-i) for i in range(3)]
@lru_cache(None)
def source(g,s):return ph.physical(g,s)
def primary(s):
 at=source(g0,s)
 if at is None or not ds(s):return
 h0,j0,_,us=at;pts=[];v=[]
 for g in range(1,120):
  a=source(g,s)
  if a is not None:pts.append(g);v.append(a)
  if len(pts)==25:break
 if len(pts)!=25:return
 hs=[]
 for n,d,k in ((0,20,3),(1,22,4)):
  ww=[]
  for i in range(k+1):
   z=interp(pts[:d+1],[int(x[n][i]) for x in v[:d+1]])
   assert all(int(z(g))==int(a[n][i]) for a,g in zip(v,pts))
   ww.append(int(z.derivative()(g0)))
  hs.append(P(ww))
 mat=row(h0,j0);der=row(*hs);assert not nmod_mat(mat,p).det()
 v=0
 for i in range(7):
  vv=list(mat);vv[i]=der[i];v+=int(nmod_mat(vv,p).det())
 gu=prod(pow(m,d,p) for m,d in zip(us,(15,12,12,1,1,1,1,1,1,6)))
 return v*iv(gu*int(P9.derivative()(g0))*(s-A)*(s-B)*int(ds(s))**5)%p
def rel():
 xs=[];data=[];px=[];pv=[]
 for s in range(125):
  v=source(g0,s)
  if v is not None:
   xs.append(s);data.append(v)
   if len(px)<16:
    a=primary(s)
    if a is not None:px.append(s);pv.append(a)
  if len(xs)==46 and len(px)==16:break
 v=interp(px[:13],pv[:13]);assert all(int(v(s))==a for s,a in zip(px,pv))
 def pol(y,n):
  a=interp(xs[:n+1],y[:n+1]);assert all(int(a(s))==z for s,z in zip(xs,y))
  return C.from_dict({(i,0,0):int(z) for i,z in enumerate(a.coeffs())})
 h=sum((pol([int(a[0][j]) for a in data],17)*R**j for j in range(4)),C.constant(0))
 q=sum((pol([int(a[2][0][i]) for a in data],2)*Y**i for i in range(3)),C.constant(0))
 l=sum((pol([int(a[2][j+1][i]) for a in data],34)*Y**i*R**j for i in range(7) for j in range(5)),C.constant(0))
 cc=q.resultant(h.resultant(l,2),1);b=P([int(cc.to_dict().get((i,0,0),0)) for i in range(cc.degrees()[0]+1)])%v
 dd,s0,q0=v.xgcd(b);assert dd==1 and s0*v+q0*b==1
 seq=[[int(i) for i in z.coeffs()] for z in (v,b,s0,q0)]
 dig=ph.sha256((';'.join(','.join(map(str,z)) for z in seq)).encode()).hexdigest()
 print('p=1783, g=684: original 7x7 derivative via seven one-row-differentiated numeric determinants, 16 fourths and 25 diagonal samples each; independent fifth 46x9')
 print('true degree-12 fourth LC',v.leading_coefficient(),'companion degree',cc.degrees()[0],'Bezout',dig)
 return dig
if __name__=='__main__':assert rel()=='38d3b90affb5114857e2b93c769ad23d81800cd200cad2ce943bb555b6e2eb66'
