"""Independent direct physical scalar build: ordinary interpolation, raw taps
at trial amplitudes 0 and 1, and two freshly reconstructed projection slices."""
from importlib.util import spec_from_file_location,module_from_spec
from pathlib import Path
import sys
sys.dont_write_bytecode=True
sp=spec_from_file_location('head',Path(__file__).resolve().parent.parent/'sdirk-eight-silent-eighth-arithmetic-cubic-fifth-closed'/'direct.py');ph=module_from_spec(sp);sp.loader.exec_module(ph)
from itertools import combinations
from flint import nmod_mpoly_ctx
from hashlib import sha256
p,t,u,A,B,m,ha,hb,k,P,iv,H,L3,L4,Z,interp,prod,van,det=[getattr(ph,j) for j in ('p','t','u','A','B','m','ha','hb','k','P','iv','six','L3','L4','Z','interp','prod','van','det')];H=H()
tags=list(combinations(range(5),3));T2=A**3+A-1-A**4*iv(4);T3=B**3+B-1-m+m*A**3-B**4*iv(4)
LA=interp((A,B),(1,(hb+m*ha)*iv(hb)));LT=interp((A,B),(T2*iv(ha),T3*iv(hb)))
def physical(g,s):
 a,b,q=g*A%p,g*B%p,g*s%p;x,c=(1-g)%p,(1-g-g*u)%p
 heads=(a,b,q);five=(*heads,c,x);four=(*heads,x);hs=(ha,hb,int(H(s)));hf=hs[-1]
 if len(set(five))!=5 or not hf:return
 m0=s-1-2*hf;m1=s*s*iv(2)-s-2*hf;al=(B*m0-m1)*iv(B-A)%p;be=(m0-al)%p
 E2=(s-A)*(s-B)%p;line=interp((A,B),(int(L4(a))*iv(ha),int(L4(b))*iv(hb)))
 D=(int(L4(q))-int(line(s))*hf)*iv(E2)%p
 if not D:return
 RA=(hf+al*ha+be*hb-int(LA(s))*hf)*iv(E2)%p
 RT=(s**3-s**4*iv(4)+2*hf+al*A**3+be*B**3-int(LT(s))*hf)*iv(E2)%p
 dl=g*g*(B-A)*E2*hf%p;ds=[dl*iv(v)%p for v in hs]
 ww=[van(five)*iv(prod(e-v for v in five if v!=e))*int(L4(e))%p for e in five]
 shapes=(Z*L4,-L4,L3);F=[interp(heads,[d*int(f(e)) for d,e in zip(ds,heads)]) for f in shapes]
 M=[[] for i in range(4)]
 for f,v0 in zip(shapes,F):
  M[0].append(P([int(v0(x)),-int(f(x))]));M[1].append(P([k*int(v0(c)),-2*int(f(c))]))
  M[2].append(P([sum(k*k*ww[i]*ds[i]**2*int(f(e)) for i,e in enumerate(heads)),2*k*ww[3]*int(v0(c))+k*k*ww[4]*int(v0(x))]))
  def der(z):
   rr=interp(four,[-d*d*int(f(e))*int(L4(e)) for e,d in zip(four,(*ds,z))]);dp=lambda e:int(f(e))*int(L4.derivative()(e))-int(f.derivative()(e))*int(L4(e))
   return van(four)*(k*k*int(rr.derivative()(c))-4*int(rr.derivative()(x))+4*z*z*(dp(c)-dp(x))+4*z*(k*int(v0.derivative()(c))*int(L4(c))-2*int(v0.derivative()(x))*int(L4(x))))%p
  M[3].append(interp((0,1,2),[der(z) for z in (0,1,2)]))
 units=(g,s-A,s-B,x-a,x-b,c-a,c-b,x-q,c-q,hf)
 def dd(v,ex):return v*iv(prod(pow(u,n,p) for u,n in zip(units,ex)))
 H0=dd(det(*M[:3]),(4,2,2,1,1,1,1,1,1));J0=dd(det(M[0],M[1],M[3]),(4,1,1,1,1,0,0,1))
 ys=[];vals=[]
 for y in range(p):
  if y in (A,B,s):continue
  q5=g*y%p;e3=(y-A)*(y-B)*(y-s)
  def tap(h):
   b0,b1,b2=y-1-2*h,y*y*iv(2)-y-2*h,y**3*iv(3)-y*y-4*h*iv(3)
   co=[(b2-(bb+cc)*b1+bb*cc*b0)*iv((aa-bb)*(aa-cc))%p for aa,bb,cc in ((A,B,s),(B,s,A),(s,A,B))]
   return (h+sum(v*e for v,e in zip(co,hs))-int(LA(y))*h)%p,(y**3-y**4*iv(4)+2*h+sum(v*e**3 for v,e in zip(co,(A,B,s)))-int(LT(y))*h)%p
  a0,b0=tap(0);a1,b1=tap(1)
  ja=(RT*(a1-a0)-RA*(b1-b0))%p;ma=(RA*b0-RT*a0)%p
  w=[P([ma*int(f0(q5))-ja*dl*int(f(q5))]) for f,f0 in zip(shapes,F)];mm=(*M,w)
  ll=sum((det(*(mm[i] for i in j)) for j in tags),P([]))
  ka0=D*a0-RA*int(L4(q5));kt0=D*b0-RT*int(L4(q5));ea=D*(a1-a0)+RA*int(line(y));et=D*(b1-b0)+RT*int(line(y))
  qg=(ka0*et-kt0*ea)*iv(D*e3)%p;ys.append(y);vals.append([qg,*[int(ll[j]) for j in range(5)]])
  if len(ys)==9:break
 out=[]
 for j in range(6):
  n=2 if not j else 6;f=interp(ys[:n+1],[v[j] for v in vals[:n+1]])
  assert all(int(f(y))==v[j] for v,y in zip(vals,ys));out.append(f)
 return H0,J0,out,units
def run(axis):
 xs=[];data=[]
 for v in range(p):
  g,s=(2,v) if axis==2 else (v,4);a=physical(g,s)
  if a is not None:xs.append(v);data.append(a)
  if len(xs)==46:break
 U=nmod_mpoly_ctx.get(('k','y','z'),p);K,Y,Z0=U.gens()
 def pol(vals,n):
  f=interp(xs[:n+1],vals[:n+1]);assert all(int(f(v))==a for a,v in zip(vals,xs))
  return U.from_dict({(i,0,0):int(q) for i,q in enumerate(f.coeffs())})
 def rz(k,n,z):return sum((pol([int(a[k][i]) for a in data],n)*Z0**i for i in range(z+1)),U.constant(0))
 h,j=rz(0,17 if axis==2 else 20,3),rz(1,20 if axis==2 else 22,4)
 F=sum((pol([int(a[2][0][i]) for a in data],2 if axis==2 else 4)*Y**i for i in range(3)),U.constant(0))
 ll=sum((pol([int(a[2][j+1][i]) for a in data],34 if axis==2 else 41)*Y**i*Z0**j for i in range(7) for j in range(5)),U.constant(0))
 rr=h.resultant(j,2)
 for i,n in enumerate((15,12,12,1,1,1,1,1,1,6)):
  if n:
   x0=pol([a[3][i]%p for a in data],3 if i==9 else 1);rr,rem=divmod(rr,x0**n);assert not rem
 C=F.resultant(h.resultant(ll,2),1)
 def uni(v):return P([int(v.to_dict().get((i,0,0),0)) for i in range(v.degrees()[0]+1)])
 a,c=uni(rr),uni(C);b=c%a;d,h,j=a.xgcd(b);assert d==1 and a*h+b*j==1
 seq=[[int(v) for v in f.coeffs()] for f in (a,b,h,j)];dig=sha256((';'.join(','.join(map(str,z)) for z in seq)).encode()).hexdigest()
 print('p=1783 independent slice',('gamma=2' if axis==2 else 's=4'),'46 clock values, 9 trial fifths each, parent grades',a.degree(),c.degree(),'digest',dig)
 assert dig==('b54cf7888685c5717d72c0c6f6cd8ac600892113f737f03ebfe2a9cc1cef9f44' if axis==2 else '1665c0c17dfc2979225f6a59c3fd1d3d9eb5c06d26c0ff2d69431a7286b98acc')
if __name__=='__main__':run(2);run(4)
