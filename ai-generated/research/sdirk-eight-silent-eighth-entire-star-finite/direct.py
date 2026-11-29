"""Independent finite constant-slice and nonflat receipts from physical scalar interpolation."""
from pathlib import Path
from importlib.util import spec_from_file_location,module_from_spec
import sys
sys.dont_write_bytecode=True
ss=spec_from_file_location('physical',Path(__file__).resolve().parent.parent/'sdirk-eight-silent-eighth-star-four-gauss-contacts'/'independent.py')
ph=module_from_spec(ss);ss.loader.exec_module(ph)
from itertools import combinations
from hashlib import sha256
from flint import nmod_mpoly_ctx
from functools import lru_cache
p,A,B,ha,hb,iv,P,Z,L4,L3,interp=map(lambda n:getattr(ph,n),('p','A','B','ha','hb','iv','P','Z','L4','L3','interp'))
def det(a,b,c):return sum(a[i]*(b[(i+1)%3]*c[(i+2)%3]-b[(i+2)%3]*c[(i+1)%3]) for i in range(3))
def sgn(q):return (-1)**sum(a>b for i,a in enumerate(q) for b in q[i+1:])
@lru_cache(None)
def point(g,s):
 M=ph.assemble(g,s)
 if M is None:return
 a,b,q=g*A%p,g*B%p,g*s%p;y=(3*s-1)*iv(2)%p;q5=g*y%p;x=(1-g)%p;c=(x-g*ph.u)%p
 h4=ph.HH(s);Dlt=g*g*(B-A)*(s-A)*(s-B)*h4%p
 LL=interp((A,B),[int(L4(a))*iv(ha),int(L4(b))*iv(hb)])
 D=(int(L4(q))-int(LL(s))*h4)*iv((s-A)*(s-B))%p
 units=(g,s-A,s-B,x-a,x-b,c-a,c-b,x-q,c-q,y-A,y-B,y-s,x-q5,c-q5,h4,1,D)
 if not all(v%p for v in units):return
 def div(f,ex):return f*iv(ph.prod(pow(v,e,p) for v,e in zip(units,ex)))
 def read(h):
  p0,p1,p2=y-1-2*h,y*y*iv(2)-y-2*h,y**3*iv(3)-y*y-4*h*iv(3)
  al=[(p2-(bb+cc)*p1+bb*cc*p0)*iv((aa-bb)*(aa-cc))%p for aa,bb,cc in ((A,B,s),(B,s,A),(s,A,B))]
  return (D*sum(a0*h0 for a0,h0 in zip(al,(ha,hb,h4)))-iv(4)*(int(L4(q5))-int(LL(y))*h))%p
 ee=4*(read(1)-read(0))%p;mm=-4*read(0)%p;W=[]
 for S in (Z*L4,-L4,L3):
  heads=(a,b,q);hs=(ha,hb,h4);F=interp(heads,[Dlt*int(S(e))*iv(h) for e,h in zip(heads,hs)])
  vals=[]
  for z in (0,1,2):
   pts=(*heads,x);RR=interp(pts,[-(Dlt*iv(h))**2*int(S(e))*int(L4(e)) for e,h in zip(heads,hs)]+[-z*int(F(x))*int(L4(x))])
   vals.append(ph.van(pts)*(Dlt*ee*int(F(q5))*int(L4(q5))+mm*int(RR(q5)))%p)
  f=interp((0,1),vals[:2]);assert int(f(2))==vals[2];W.append(f)
 M.append(W);F=[int(v[0]) for v in M[4]];ix=(0,1,2,5)
 def cc(i,k):return [int(q[k]) for q in M[i]]
 n=0
 for i,j in combinations(ix,2):
  k,l=[q for q in ix if q not in (i,j)]
  n+=sgn((i,j,k,l))*det(F,cc(i,0),cc(j,0))*det(F,cc(k,1),cc(l,1))
 n=div(n,(18,8,8,2,2,1,1,2,1,3,3,3,1,1,3,0,2))%p
 fcn=[(3,1,1,0,0,0,0,0,0,1,1,1),(6,3,3,1,1,0,0,1,0,1,1,1,0,0,1),(6,3,3,0,0,1,1,0,1,1,1,1,0,0,1)]
 mm0=[div(det(M[i],M[j],M[4]),ns) for (i,j),ns in zip(combinations((0,1,2),2),fcn)]
 T=div(det(*[[int(f[i]) for i in range(3)] for f in mm0]),(5,3,3,1,1,1,1,1,1,0,0,0,0,0,1,0,2))%p
 m0=div(det(M[0],M[1],M[2]),(4,2,2,1,1,1,1,1,1));m1=div(det(M[0],M[1],M[3]),(4,1,1,1,1,0,0,1))
 return n,T,div(int(m1[4]),(1,))%p,div(int(m0[0]),(7,3,3,0,0,0,0,0,0,0,0,0,0,0,2,0,1))%p,int(m0[3])
def checked(xs,ys,d):
 f=interp(tuple(xs[:d+1]),ys[:d+1]);assert all(int(f(x))==y for x,y in zip(xs,ys));return f
def setup(gen,n):
 xs=[];ls=[]
 for j in range(p):
  data=gen(j)
  if data is not None:xs.append(j);ls.append(data)
  if len(xs)==n:break
 assert len(xs)==n
 return xs,ls
def gate(tag,f,h):
 w,a,b=f.xgcd(h);assert w==1 and a*f+b*h==1
 dig=sha256((';'.join(','.join(str(int(c)) for c in q.coeffs()) for q in (f,h,a,b))).encode()).hexdigest()
 print(p,tag,'degrees and LC',(f.degree(),int(f.leading_coefficient())),(h.degree(),int(h.leading_coefficient())),'digest',dig)
def main():
 for tag,M,n,d,e in [('g=2',lambda s:point(2,s),25,15,21),('s=4',lambda g:point(g,4),48,31,44)]:
  xs,ls=setup(M,n);gate(tag,checked(xs,[q[0] for q in ls],d),checked(xs,[q[1] for q in ls],e))
 xs=[];grid=[]
 for g in range(1,p):
  if len({g*A%p,g*B%p,(1-g)%p,(1-g*(1+ph.u))%p})<4:continue
  ys,ls=setup(lambda s:point(g,s),7)
  assert len(set(q[2] for q in ls))==1
  grid.append((ls[0][2],checked(ys,[q[3] for q in ls],3),checked(ys,[q[4] for q in ls],2)));xs.append(g)
  if len(xs)==18:break
 L=checked(xs,[q[0] for q in grid],13);K=nmod_mpoly_ctx.get(('g','s'),p);U=[]
 for j,(d,e) in enumerate(((9,3),(14,2)),start=1):
  cc={}
  for l in range(e+1):
   v=checked(xs,[int(q[j][l]) for q in grid],d)
   for i,h in enumerate(v.coeffs()):cc[i,l]=int(h)
  U.append(K.from_dict(cc))
 r=U[0].resultant(U[1],1);R=P([r.to_dict().get((i,0),0) for i in range(r.degrees()[0]+1)]);gate('flat',L,R)
 print('Original scalar six-stage pencil, signed-fifth interpolation and three projectors all agree. Slice panels: 25 fourth clocks, 48 diagonals; nonflat panel: 18 diagonals x 7 pegs, each with held-out values.')
if __name__=='__main__':main()
