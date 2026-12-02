from pathlib import Path
import importlib.util,sys
from functools import reduce
from itertools import combinations
from flint import nmod_poly as PP,nmod_mpoly_ctx as MC
here=Path(__file__).resolve().parent;R=here.parent
sys.path.insert(0,str(R/'sdirk-nine-seven-edge-third-signed-zero-unique-sink-match'));from sinks import data,curve,det
sp=importlib.util.spec_from_file_location('quadratic_coefficients',R/'sdirk-nine-seven-edge-third-late-sink-zero-coupling-excluded/charts.py');cc=importlib.util.module_from_spec(sp);sp.loader.exec_module(cc)
def sysf(q,u,s,p,cn,iv,ex):
 o,e=cn(0),cn(1);I=7*q;c=3*q;Q,x=cc.dual(s,p,cn,iv);y=Q(s)-x;qa=Q(q);ua=Q(u);q0,q1=Q(0),Q(1)
 g=curve.head(qa,ua,x,y,Q,Q.inv);uu=g['old'];G=curve.fac(uu[:4]);uc=curve.ev(G,Q(c));w=g['sc'];L=g['L'];M=g['m'];l3=L(3);S=[Q(I)*(g['Y']-Q(I)*g['D']),-g['Y'],g['D']];B=g['B'](S[0]);psi=lambda f:M(2,curve.mul(S,f))-M(3,curve.mul(B,f));dk=psi(l3)
 def rows(E):
  ac=M(3,curve.mul(E,l3));Z=[]
  for j,h in enumerate(uu):
   if j==4:a,d=ac,dk;fm,fn=uc-w*curve.ev(l3,h),w
   else:
    V=curve.fac(uu[:j]+uu[j+1:4]);vc=curve.ev(V,Q(c));a=uc*M(3,curve.mul(E,V))-w*ac*vc;d=uc*psi(V)-w*dk*vc;fm,fn=-curve.ev(l3,h),q1
   W=curve.ev(B,h)*a+curve.ev(E,h)*d;l=Q(I)-h;ll=curve.ev(L(2),l);Z.append([4*fm*W,-fn*((2*l-(l-4)*ll)*W+3*ll*curve.ev(S,h)*a)])
  return Z
 zz=[rows(E)for E in ([q0,q0,q1],[q1],[q0,q1])];old=[[r[j][i]for i in (0,1)for r in zz]for j in range(5)];assert all(k.b==o for j in (0,1,4)for k in old[j]);assert all(a.a+s*a.b==b.a and -a.b==b.b for a,b in zip(old[2],old[3]))
 phi=c*c-c*s+p;Vx=curve.fac([Q(u),Q(2-u),y]);vx=curve.ev(Vx,Q(c));delta=[(v+vx*w)*(y-Q(c))for v,w in zip(old[2],old[4])];divx=[Q(ex(v.a,phi),ex(v.b,phi))for v in delta]
 z=[[ex(k.a,phi)for k in old[j]]for j in (0,1)]+[[k.a for k in divx],[k.b for k in divx],[k.a for k in old[4]]]
 # Whole clipped first mark on all seven rows, specialized at the actual matching fifth.
 ma,_=curve.raw(qa,ua,x,y,Q,Q.inv);last=ma[-1];tau=S[0];k=[last[v][j][0]+tau*last[v][j][1]for v in(2,1)for j in range(3)];assert all(v.b==o for v in k);z.append([v.a if j<3 else -v.a for j,v in enumerate(k)])
 return z
def slices(mat,cn):
 o,e=cn(0),cn(1);bank={}
 for J in combinations(range(6),3):
  # Cubic in eta, straight product
  from sinks import perm
  rows=[[[mat[a][b],mat[a][3+b]]for b in range(3)]for a in J]
  co=[o]*4
  for P,sg in perm(3):
   v=curve.mul(curve.mul(rows[0][P[0]],rows[1][P[1]]),rows[2][P[2]]);co=[a+sg*b for a,b in zip(co,v)]
  bank[J]=co
 return [(J,det([bank[T]for T in combinations(J,3)]))for J in combinations(range(6),4)]
