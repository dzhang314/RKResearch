"""Independent physical interpolation of both complete terminal-pivot reductions.
Only the directly assembled physical rows, never the symbolic polys, are imported."""
from pathlib import Path
from importlib.util import spec_from_file_location,module_from_spec
import sys
sys.dont_write_bytecode=True
sp0=spec_from_file_location('physical',Path(__file__).resolve().parent.parent/'sdirk-eight-silent-eighth-star-four-gauss-contacts'/'independent.py')
ph=module_from_spec(sp0);sp0.loader.exec_module(ph)
from hashlib import sha256
from flint import nmod_mpoly_ctx
from functools import reduce
p,t,u,A,B,ha,hb,C,S,V,P,Z=map(lambda n:getattr(ph,n),('p','t','u','A','B','ha','hb','C','S','V','P','Z'))
iv=ph.iv
G0=P([17,-825,20170,-320520,3616560,-30205800,190510800,-912794400,3303417600,-8812944000,16130016000,-16595712000,4741632000])
SG=P([587,1240,996,889,819,1427,1318,992,786,17,9,1602])
def powers(j,sample):
 a=(3,2,2,1,1,0,0,1,0,1,1,1,1,0,1) if j==0 else (3,2,2,0,0,1,1,0,1,1,1,1,0,1,1)
 b=(2,1,1,0,0,0,0,0,0,1,1,1)
 c=(6,3,3,0,0,1,1,0,1,1,1,1,0,0,1) if j==0 else (6,3,3,1,1,0,0,1,0,1,1,1,0,0,1)
 d=(7,3,3,1,1,1,1,1,1) if j==0 else (7,3,3,2,2,0,0,2,0)
 e=(2,2,2,1,1,0,0,1,0,0,0,0,0,0,1) if j==0 else (2,2,2,0,0,1,1,0,1,0,0,0,0,0,1)
 f=(4,4,4,1,1,0,0,1,0,0,0,0,0,0,3) if j==0 else (4,4,4,0,0,1,1,0,1,0,0,0,0,0,3)
 return a,b,c,d,e,f
def sample(g,rows,j):
 a,b=g*A,g*B;q=g*S;y=(3*S-1)*iv(2);q5=g*y;x=1-g;c=x-g*u;H=(6-18*S+9*S*S-S**3)*iv(8)
 units=(g,S-A,S-B,x-a,x-b,c-a,c-b,x-q,c-q,y-A,y-B,y-S,x-q5,c-q5,H,V)
 L=lambda x:x**4-2*x**3+9*iv(7)*x*x-2*iv(7)*x+iv(70)
 LL=((B-S)*(L(a)%p)*iv(ha)+(S-A)*(L(b)%p)*iv(hb))*iv(B-A)
 D,rr=divmod(L(g*S)-LL*H,(S-A)*(S-B));assert not rr
 def divs(v,exp,Dpow=0):
  for h,n in zip(units,exp):
   if n:
    if isinstance(h,int):v*=iv(h**n)
    else:v,r0=divmod(v,h**n);assert not r0
  if Dpow:v,r0=divmod(v,D);assert not r0
  return v
 def cf(f,i):return C.from_dict({(a,0):v for (a,b),v in f.to_dict().items() if b==i})
 aa,bb,cc,dd,ee,ff=powers(j,g);F=rows[4];M=rows[j];m=1-j
 y0=divs(ph.det(F,[cf(v,0) for v in M],[cf(v,1) for v in M]),aa,1)
 L1=divs(M[0]*F[1]-M[1]*F[0],bb,1);L2=divs(M[0]*F[2]-M[2]*F[0],bb)
 H1=divs(ph.det(rows[m],rows[2],F),cc);H2=divs(ph.det(rows[m],rows[2],rows[3]),dd)
 return [ph.un(f) for f in (y0,divs(ph.fixed(L1,H1,1,2),ee,1),divs(ph.fixed(L1,H2,1,4),ff),divs(ph.fixed(L2,H2,1,4),ff))]
def put(X,q):return X.from_dict({(i,0):v for i,v in enumerate(q.coeffs())})
def go():
 xs=[];grid=[[],[]]
 for g in range(1,p):
  if len({v%p for v in (g*A,g*B,1-g,1-g-g*u)})!=4:continue
  M=ph.sp(g)
  for j in (0,1):grid[j].append(sample(g,M,j))
  xs.append(g)
  if len(xs)==72:break
 K=nmod_mpoly_ctx.get(('g','s'),p);gg,s=K.gens();fg=put(K,G0);sg=put(K,SG)
 uni=lambda f:P([f.to_dict().get((i,0),0) for i in range(f.degrees()[0]+1)])
 for j in (0,1):
  polys=[]
  for l,(deg1,deg2) in enumerate([(9,3),(34,17),(57,25),(69,33)]):
   d={}
   for ei in range(deg2+1):
    vals=[int(row[l][ei]) for row in grid[j]];xx=ph.interp(tuple(xs[:deg1+1]),vals[:deg1+1])
    assert all(int(xx(x))==v for x,v in zip(xs,vals))
    for i,v in enumerate(xx.coeffs()):d[i,ei]=int(v)
   f=K.from_dict(d);assert f.degrees()==(deg1,deg2);polys.append(f)
  Y,*qq=polys;R=[uni(Y.resultant(x,1)) for x in qq];k,rx=divmod(R[0],Z**10*G0**3);assert not rx and k.degree()==209
  assert [f.degree() for f in R]==[255,396,504] and k.gcd(R[1]).degree()==24 and k.gcd(R[1]).gcd(R[2])==1
  # Verify the published projection of s0 before treating it as a root in the entire 12-algebra.
  yy=sum((int(v)*gg**i*sg**l for (i,l),v in Y.to_dict().items()),K.constant(0))
  assert not yy%fg
  cc,rx=divmod(Y-yy,s-sg);assert not rx;cc=cc%fg;assert cc.degrees()[1]==2
  ts=uni(cc.resultant(qq[0],1))%G0
  for lam in range(1,p):
   reg=(R[1]+lam*R[2])%k
   if reg.gcd(k)==1:break
  for label,f,h in [('regular',k,reg),('residual',G0,ts)]:
   w,a,b=f.xgcd(h);assert w==1 and a*f+b*h==1
   ds=sha256((';'.join(','.join(str(int(x)) for x in pp.coeffs()) for pp in (f,h,a,b))).encode()).hexdigest()
   print('terminal',j,p,label,'full-vector digest',ds)
 print('All four bivariate necessary parents per terminal rebuilt from 72 distinct diagonals, 31 head clocks per diagonal, 4 ratios per head; disjoint validation values pass.')
if __name__=='__main__':go()
