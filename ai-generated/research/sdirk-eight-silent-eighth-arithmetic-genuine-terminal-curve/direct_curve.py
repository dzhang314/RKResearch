"""Independent physical fourth-clock slice of each removed and retained factor."""
from pathlib import Path
from importlib.util import spec_from_file_location,module_from_spec
from itertools import combinations
from hashlib import sha256
import sys
sys.dont_write_bytecode=True
sp=spec_from_file_location('phys',Path(__file__).resolve().parent.parent/'sdirk-eight-silent-eighth-entire-arithmetic-clock-finite'/'direct.py');ph=module_from_spec(sp);sp.loader.exec_module(ph)
from proper import checks
p,t,u,A,B,ha,hb,k,P,iv,H,L4,L3,Z,interp,prod,van,det=(getattr(ph,j) for j in ('p','t','u','A','B','ha','hb','k','P','iv','H','L4','L3','Z','interp','prod','van','det'))
g=2
def point(s):
 a,b,q=g*A%p,g*B%p,g*s%p;x,c=(1-g)%p,(1-g-g*u)%p;heads=(a,b,q);five=(*heads,c,x);four=(*heads,x);hv=int(H(s))
 if len(set(five))!=5 or not hv:return
 hs=(ha,hb,hv);e2=(s-A)*(s-B);line=interp((A,B),(int(L4(a))*iv(ha),int(L4(b))*iv(hb)))
 d0=(int(L4(q))-int(line(s))*hv)*iv(e2)%p
 if not d0:return
 gu=(g,s-A,s-B,x-a,x-b,c-a,c-b,x-q,c-q,hv,d0)
 def div(w,ex):return w*iv(prod(pow(v,n,p) for n,v in zip(ex,gu)))
 dl=g*g*(B-A)*e2*hv%p;ds=[dl*iv(v)%p for v in hs];w=[van(five)*iv(prod(e-z for z in five if z!=e))*int(L4(e))%p for e in five]
 M=[[] for _ in range(4)]
 for shape in (Z*L4,-L4,L3):
  F=interp(heads,[d*int(shape(e)) for d,e in zip(ds,heads)])
  M[0].append(P([int(F(x)),-int(shape(x))]));M[1].append(P([k*int(F(c)),-2*int(shape(c))]))
  M[2].append(P([sum(k*k*w[i]*ds[i]**2*int(shape(e)) for i,e in enumerate(heads)),2*k*w[3]*int(F(c))+k*k*w[4]*int(F(x))]))
  def deriv(z):
   R=interp(four,[-dd*dd*int(shape(e))*int(L4(e)) for e,dd in zip(four,(*ds,z))]);wp=lambda e:int(shape(e))*int(L4.derivative()(e))-int(shape.derivative()(e))*int(L4(e))
   return van(four)*(k*k*int(R.derivative()(c))-4*int(R.derivative()(x))+4*z*z*(wp(c)-wp(x))+4*z*(k*int(F.derivative()(c))*int(L4(c))-2*int(F.derivative()(x))*int(L4(x))))%p
  M[3].append(interp((0,1,2),[deriv(z) for z in (0,1,2)]))
 h=div(det(M[0],M[1],M[2]),(4,2,2,1,1,1,1,1,1));j=div(det(M[0],M[1],M[3]),(4,1,1,1,1,0,0,1));v2=det(M[0],M[2],M[3]);v3=det(M[1],M[2],M[3])
 fs=[]
 for e,he in ((a,ha),(b,hb)):
  L=interp((e,q),(int(L4(e))*iv(he),int(L4(q))*iv(hv)))
  fs.append(g*hv*(k*int(L(c))*int(L4(x))-2*int(L(x))*int(L4(c)))%p)
 fs.append(div(int(h[0]),(7,3,3,0,0,0,0,0,0,2,1))%p)
 cross=[M[0][i]*M[1][j]-M[1][i]*M[0][j] for i,j in ((1,2),(2,0),(0,1))]
 det3=lambda a,b,c:sum(a[i]*(b[(i+1)%3]*c[(i+2)%3]-b[(i+2)%3]*c[(i+1)%3]) for i in range(3))
 val=det3(*[[int(f[n]) for f in cross] for n in range(3)])
 fs.append(div(val,(4,3,3,1,1,1,1,1,1,1))%p)
 return (h,j,v2,v3),fs
def run():
 xs=[];rows=[]
 for s in range(100):
  v=point(s)
  if v is not None:xs.append(s);rows.append(v)
  if len(xs)==40:break
 U=ph.nmod_mpoly_ctx.get(('s','z'),p)
 def ip(vals,n):
  f=interp(xs[:n+1],vals[:n+1]);assert all(int(f(s))==a for s,a in zip(xs,vals))
  return f
 vv=[]
 for j,(n,d) in enumerate(((17,3),(20,4),(31,4),(31,4))):
  ds={}
  for k in range(d+1):
   f=ip([int(v[0][j][k]) for v in rows],n)
   for i,z in enumerate(f.coeffs()):ds[i,k]=int(z)
  vv.append(U.from_dict(ds))
 fac=[]
 for j,n in enumerate((3,3,3,4)):
  f=ip([v[1][j] for v in rows],n);fac.append(U.from_dict({(i,0):int(z) for i,z in enumerate(f.coeffs())}))
 for seq in checks(p,vv,fac):pass
 print('Independent p=1783, g=2, forty literal fourths; reconstructed three cubic factors, rank quartic and four full ratio minors from physical interpolation.')
if __name__=='__main__':run()
