"""Rebuild the three terminal rows and rank cuts directly at 1783, then
repeat both quotient and exceptional-field tests by a second method."""
from importlib.util import spec_from_file_location,module_from_spec
from pathlib import Path
from itertools import combinations
from hashlib import sha256
from flint import nmod_mpoly_ctx
import sys
sys.dont_write_bytecode=True
SRC=Path(__file__).resolve().parent.parent/'sdirk-eight-silent-eighth-arithmetic-cubic-fifth-closed'/'direct.py'
z=spec_from_file_location('physical',SRC);ph=module_from_spec(z);z.loader.exec_module(ph)
p,t,u,A,B,ha,hb,k,P,iv,H,L3,L4,Z,interp,prod,van=[getattr(ph,j) for j in ('p','t','u','A','B','ha','hb','k','P','iv','six','L3','L4','Z','interp','prod','van')];H=H()
ex0=(4,4,4,1,1,1,1,1,1,1);exG=(4,4,4,1,1,2,2,1,2,1,3);exH=(4,4,4,2,2,1,1,2,1,1,3);exI=(4,4,4,1,1,2,2,1,2,1)
X=nmod_mpoly_ctx.get(('g','s'),p);gg,ss=X.gens()
def point(g,s):
 a,b,q=g*A%p,g*B%p,g*s%p;x,c=(1-g)%p,(1-g-g*u)%p
 heads=(a,b,q);five=(*heads,c,x);h=int(H(s))
 if len(set(five))!=5 or not h:return
 e2=(s-A)*(s-B);L=interp((A,B),(int(L4(a))*iv(ha),int(L4(b))*iv(hb)))
 D=(int(L4(q))-int(L(s))*h)*iv(e2)%p
 if not D:return
 us=(g,s-A,s-B,x-a,x-b,c-a,c-b,x-q,c-q,h,D)
 def div(v,ex):return v*iv(prod(pow(x,n,p) for x,n in zip(us,ex)))
 dl=g*g*(B-A)*e2*h%p;ds=[dl*iv(e)%p for e in (ha,hb,h)]
 w=[van(five)*iv(prod(e-v for v in five if v!=e))*int(L4(e))%p for e in five]
 M=[[],[],[]]
 for shape in (Z*L4,-L4,L3):
  F=interp(heads,[d*int(shape(e)) for d,e in zip(ds,heads)])
  M[0].append(P([int(F(x)),-int(shape(x))]));M[1].append(P([k*int(F(c)),-2*int(shape(c))]))
  M[2].append(P([sum(k*k*w[i]*ds[i]**2*int(shape(e)) for i,e in enumerate(heads)),2*k*w[3]*int(F(c))+k*k*w[4]*int(F(x))]))
 def minor(i,j,l,m,ex):return div(M[i][l]*M[j][m]-M[i][m]*M[j][l],ex)
 aa=minor(0,1,0,1,());bb=minor(0,1,0,2,());cc=minor(0,1,1,2,())
 jp=(3,2,2,1,1,0,0,1);ee=minor(0,2,0,1,jp);ff=minor(1,2,0,1,(3,2,2,0,0,1,1,0,1));ii=minor(0,2,1,2,jp)
 if min(v.degree() for v in (aa,bb,cc,ee,ff,ii))<2:return
 result=lambda a,b,ex:int(div(int(a.resultant(b)),ex))%p
 raw9=(k*g*int(L(c*iv(g)%p))*int(L4(x))-2*g*int(L(x*iv(g)%p))*int(L4(c)))%p
 return [result(bb,cc,ex0),result(aa,ee,exG),result(aa,ff,exH),result(cc,ii,exI),D,raw9]
def ip(xs,ys,n):
 f=interp(xs[:n+1],ys[:n+1]);assert all(int(f(v))==k for v,k in zip(xs,ys));return f
def source():
 pgs=[];grid=[]
 for g in range(1,p):
  xs=[];sh=[]
  for s in range(42):
   v=point(g,s)
   if v is not None:xs.append(s);sh.append(v)
   if len(xs)==16:break
  if len(xs)!=16:continue
  grid.append([ip(xs,[k[i] for k in sh],d) for i,d in enumerate((7,6,6,12,2,0))]);pgs.append(g)
  if len(pgs)==40:break
 outs=[]
 for i,(ng,ns) in enumerate(((28,7),(31,6),(31,6),(35,12),(4,2),(9,0))):
  z={}
  for j in range(ns+1):
   q=ip(pgs,[int(v[i][j]) for v in grid],ng)
   for k,m in enumerate(q.coeffs()):z[k,j]=int(m)
  f=X.from_dict(z);assert f.degrees()==(ng,ns);outs.append(f)
 return outs
def uni(f):return P([int(f.to_dict().get((j,0),0)) for j in range(f.degrees()[0]+1)])
def lift(v):return X.from_dict({(i,0):int(z) for i,z in enumerate(v.coeffs())})
def cert(a,b):
 q=b%a;d,h,j=a.xgcd(q);assert d==1 and a*h+q*j==1
 seq=[[int(z) for z in v.coeffs()] for v in (a,q,h,j)]
 return sha256((';'.join(','.join(map(str,z)) for z in seq)).encode()).hexdigest()
def run():
 F,G,H0,I,D,raw=source();pp=uni(raw);p9=pp*iv(pp.leading_coefficient());N=lift(p9)
 a,b,c=(uni(F.resultant(v,1)) for v in (G,H0,I));assert (a.degree(),b.degree(),c.degree())==(385,385,581)
 a,rem=divmod(a,Z**12);assert not rem;c,rem=divmod(c,p9**2);assert not rem
 regular=cert(a,b+c)
 def cf(x,j):return X.from_dict({(i,0):v for (i,k),v in x.to_dict().items() if k==j})
 d=D%N;h,a0,b0=uni(cf(d,2)).xgcd(p9);assert h==1;d=(d*lift(a0))%N;assert cf(d,2)==1
 def quotient(v):
  h=v%N;c=X.constant(0)
  while h and h.degrees()[1]>=2:
   k=h.degrees()[1];q=cf(h,k)*ss**(k-2);c+=q;h=(h-q*d)%N
  assert not h and not (v-c*d)%N
  return c
 ff,ii=quotient(F),quotient(I);assert (ff.degrees()[1],ii.degrees()[1])==(5,9)
 exceptional=cert(p9,uni(ff.resultant(ii,1)))
 print('p=1783: 40 distinct diagonal checks with 16 separate fourth clocks each; four rank parents, D and P9 independently interpolated, head and tail from physical Vandermondes')
 print('off the affine law: projection grades 385,385,581, divided primary 373; Bezout',regular)
 print('on the complete degree-nine algebra: divided (5,9) original parents; Bezout',exceptional)
 assert regular=='c6dc5501128f4962209f58b03656e8bd9279eeafc047807caf8dc390020e9182' and exceptional=='efbeb49b9e6075bd30c1f3f86aa883c12ce87aa5ed72a9796076a823a41e7db6'
if __name__=='__main__':run()
