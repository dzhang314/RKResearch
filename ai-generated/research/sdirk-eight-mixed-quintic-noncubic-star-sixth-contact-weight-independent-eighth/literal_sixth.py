"""Independent actual-sixth residual at the true cubic through four literal earlier amplitudes."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'sdirk-eight-mixed-quintic-noncubic-star-fifth-pivots-weight-independent-eighth'))
from literal_pivots import interp,dg,nmod_poly,nmod_mpoly_ctx
def direct(m,v,t):
 X=nmod_poly([0,1],m);iv=lambda z:pow(int(z)%m,-1,m);a=(2+2*v)%m;b=(2-2*v)%m;U=(t+1)%m;e=(X-a)*(X-b);H=nmod_poly([6,-18,9,-1],m)*iv(8);L=nmod_poly([U**4*iv(70),-2*U**3*iv(7),9*U*U*iv(7),-2*U,1],m);l=interp((a,b),[int(L(j))*iv(H(j)) for j in (a,b)],m)
 if not U:return
 def taps(ns,M):
  V=X*0+1
  for q in ns:V*=X-q
  c=[]
  for q in ns:
   z,rem=divmod(V,X-q);assert rem.is_zero();c.append(sum(int(g)*m0 for g,m0 in zip(z.coeffs(),M))*iv(z(q))%m)
  assert all(sum(f*pow(z,j,m) for f,z in zip(c,ns))%m==y%m for j,y in enumerate(M));return c
 def rh(s):
  y=(3*s-1)*iv(2)%m;ns=[a,b,s,y]
  if len(set(ns))<4:return
  d=(int(L(s))-int(l(s))*int(H(s)))*iv(e(s))%m
  if not d:return
  h=[int(H(k)) for k in ns[:3]]
  def er(v):
   M=(y-1-2*v,y*y*iv(2)-y-2*v,y**3*iv(3)-y*y-4*v*iv(3));z=taps(ns[:3],M);return (sum(f*i for f,i in zip(z,h))-(int(L(y))-int(l(y))*v)*iv(4*d))%m
  a0=er(0);sl=(er(1)-a0)%m
  if not sl:return
  F=4*d*sl%m;h.append(-a0*iv(sl)%m);ph=interp(ns,h,m);out=[]
  for j in [z for z in range(18) if z not in ns][:5]:
   hj=int(ph(j));mu=(int(L(j))-int(l(j))*hj)*iv(4*d)%m;M=(j-1-2*hj,j**2*iv(2)-j-2*hj,j**3*iv(3)-j*j-4*hj*iv(3),j**4*iv(4)-j**3+(2*j-2)*hj+mu);z=taps(ns,M);N=1
   for q in ns:N=N*(j-q)%m
   out.append(4*d*F*F*(mu-sum(i*k for i,k in zip(h,z)))*iv(N)%m)
  assert len(set(out))==1;return out[0]
 ns=[];st=[]
 for s in range(80):
  q=rh(s)
  if q is not None:ns.append(s);st.append(q)
  if len(st)==9:break
 assert len(st)==9;v0=interp(ns[:7],st[:7],m);assert all(v0(x)==y for x,y in zip(ns,st));return v0
def full(m,v):
 C=nmod_mpoly_ctx.get(('t','r','p'),m);xs=[];arr=[]
 for t in range(32):
  z=direct(m,v,t)
  if z is not None:xs.append(t);arr.append(z)
  if len(xs)==15:break
 cf={}
 for j in range(7):
  q=interp(xs[:13],[x[j] for x in arr[:13]],m);assert all(q(t)==z[j] for t,z in zip(xs,arr));cf.update({(k,0,j):int(a) for k,a in enumerate(q.coeffs())})
 return C.from_dict(cf)
