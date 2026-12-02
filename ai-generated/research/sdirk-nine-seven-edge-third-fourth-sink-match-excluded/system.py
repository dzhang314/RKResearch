"""Six true trilinear rows and a division-free four-row Dixon gate."""
from pathlib import Path
import importlib.util,sys
from functools import reduce
from itertools import combinations
from flint import nmod_poly as PP,nmod_mpoly_ctx as MC
here=Path(__file__).resolve().parent;R=here.parent
sys.path.insert(0,str(R/'sdirk-nine-seven-edge-third-signed-zero-unique-sink-match'));from sinks import data,curve,det
sp=importlib.util.spec_from_file_location('quadratic_coefficients',R/'sdirk-nine-seven-edge-third-late-sink-zero-coupling-excluded/charts.py');cc=importlib.util.module_from_spec(sp);sp.loader.exec_module(cc)
from itertools import permutations,product
from functools import lru_cache
def sys4(q,u,s,p,cn,iv,ex):
 o,e=cn(0),cn(1);I=7*q;c=3*q;Q,x=cc.dual(s,p,cn,iv);y=Q(s)-x;z=Q(0);g=curve.head(Q(q),Q(u),x,y,Q,Q.inv);H=g['old'];uc=curve.ev(curve.fac(H[:4]),Q(c));w=g['sc'];L=g['L'];M=g['m'];l3=L(3);V=[curve.fac(H[:j]+H[j+1:4])for j in range(4)]
 def load(r,t):
  E=curve.fac([Q(I),r]);A=M(3,curve.mul(E,l3));S=[t,-g['Y'],g['D']];B=g['B'](t);ps=lambda f:M(2,curve.mul(S,f))-M(3,curve.mul(B,f));Z=ps(l3);out=[]
  for k,h in enumerate(H):
   if k==4:a,d=A,Z;gm,gn=uc-w*curve.ev(l3,h),w
   else:
    vc=curve.ev(V[k],Q(c));a=uc*M(3,curve.mul(E,V[k]))-w*A*vc;d=uc*ps(V[k])-w*Z*vc;gm,gn=-curve.ev(l3,h),Q(1)
   W=curve.ev(B,h)*a+curve.ev(E,h)*d;l=Q(I)-h;lh=curve.ev(L(2),l);out.append([4*gm*W,-gn*((2*l-(l-4)*lh)*W+3*lh*curve.ev(S,h)*a)])
  return out
 grid=[[load(Q(r),Q(t))for t in (0,1)]for r in(0,1)]
 def co(i,j,a,b):
  v=grid[a][b][i][j]
  if a:v-=grid[0][b][i][j]
  if b:v-=grid[a][0][i][j]
  if a and b:v+=grid[0][0][i][j]
  return v
 rr=[[co(i,j,a,b)for a,b,j in product((0,1),repeat=3)]for i in range(5)];ta,_=curve.raw(Q(q),Q(u),x,y,Q,Q.inv);mark=ta[-1];gall=[]
 for a,b,j in product((0,1),repeat=3):
  v=mark[2 if j==0 else 1];Z=v[0][b]-Q(I)*v[2][b]if a==0 else Q(I)*v[1][b]-v[2][b];gall.append(Z if j==0 else -Z)
 assert all(v.b==o for u0 in [rr[0],rr[1],rr[4],gall]for v in u0)and all(a.a+s*a.b==b.a and -a.b==b.b for a,b in zip(rr[2],rr[3]))
 phi=c*c-c*s+p;vx=curve.ev(V[2],Q(c));dif=[(a+vx*b)*(y-Q(c))for a,b in zip(rr[2],rr[4])];div=[Q(ex(a.a,phi),ex(a.b,phi))for a in dif]
 return [[ex(v.a,phi)for v in rr[j]]for j in (0,1)]+[[a.a for a in div],[a.b for a in div],[v.a for v in rr[4]],[v.a for v in gall]]
lb=list(product((0,1),repeat=3));un=list(product(range(2),range(3)));br=list(product(range(3),range(2)))
def tplt():
 M={}
 for J in combinations(range(8),4):
  out={}
  for pm in permutations(J):
   r=[lb[i]for i in pm]
   if r[0][0] or not r[1][0] or not r[2][1] or not r[3][2]:continue
   U=r[0][1]+r[1][1],r[0][2]+r[1][2]+r[2][2];B=r[2][0]+r[3][0],r[3][1];sg=(-1)**sum(a>b for i,a in enumerate(pm)for b in pm[i+1:]);out[U,B]=out.get((U,B),0)+sg
  out={k:v for k,v in out.items()if v};assert all(x in un and y in br for x,y in out)
  assert all(sum(lb[j][1]for j in J)==x[0]+y[1]+1 for x,y in out);M[J]=out
 return M
tpl=tplt()
def fastdet(A):
 n=len(A)
 @lru_cache(None)
 def go(ix):
  if len(ix)==1:return A[-1][ix[0]]
  return sum(((-1)**j*A[n-len(ix)][i]*go(ix[:j]+ix[j+1:])for j,i in enumerate(ix)),0)
 res=go(tuple(range(n)));go.cache_clear();return res
def dixon(A,cn):
 z=cn(0);D=[[z]*6 for i in range(6)]
 for J,co in tpl.items():
  if not co:continue
  v=fastdet([[r[j]for j in J]for r in A])
  for (x,y),sg in co.items():
   i,j=un.index(x),br.index(y);D[i][j]+=sg*v
 return fastdet(D)
