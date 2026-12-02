from pathlib import Path
import sys
here=Path(__file__).resolve().parent;R=here.parent;sys.path.insert(0,str(R/'sdirk-nine-seven-edge-third-signed-zero-unique-sink-match'))
from sinks import data,curve,det
from itertools import combinations
from functools import lru_cache,reduce
from flint import nmod_mpoly_ctx as MC,nmod_poly as PP
def true2(q,u,y,cn,iv,ex):
 o,e=cn(0),cn(1);I=7*q;c=3*q;g=curve.head(q,u,I,y,cn,iv);H=g['old'];U=curve.fac(H[:4]);uc=curve.ev(U,c);w=g['sc'];L=g['L'];M=g['m'];l3=L(3);Vs=[curve.fac(H[:j]+H[j+1:4])for j in range(4)]
 def on(t,E):
  S=[t,-g['Y'],g['D']];B=g['B'](t);psi=lambda f:M(2,curve.mul(S,f))-M(3,curve.mul(B,f));aa=M(3,curve.mul(E,l3));ds=psi(l3);out=[]
  for j,h in enumerate(H):
   if j==4:a,d=aa,ds;gm,gn=uc-w*curve.ev(l3,h),w
   else:
    V=Vs[j];vc=curve.ev(V,c);a=uc*M(3,curve.mul(E,V))-w*aa*vc;d=uc*psi(V)-w*ds*vc;gm,gn=-curve.ev(l3,h),e
   W=curve.ev(B,h)*a+curve.ev(E,h)*d;l=I-h;ll=curve.ev(L(2),l);out.append((4*gm*W,-gn*((2*l-(l-4)*ll)*W+3*ll*curve.ev(S,h)*a)))
  return out
 Z=[[on(t,E)for E in ([o,o,e],[e],[o,e])]for t in (o,e)]
 cs=[[[Z[0][j][i][b]if k==0 else Z[1][j][i][b]-Z[0][j][i][b]for b in (0,1)]for k in (0,1)for j in range(3)]for i in range(5)]
 for j in (0,1,2):cs[j]=[[ex(a,y-c)for a in e]for e in cs[j]]
 T,_=curve.raw(q,u,I,y,cn,iv);r=T[-1];z=[[r[2][j][k],-r[1][j][k]]for k in(0,1)for j in range(3)]
 cs.append(z);return cs
def wedge(mat,ids,one,zero):
 @lru_cache(None)
 def minor(rr,cc):
  if not rr:return [one]
  v=[zero]*(len(rr)+1)
  for i,j in enumerate(cc):
   w=curve.mul(mat[rr[0]][j],minor(rr[1:],cc[:i]+cc[i+1:]));v=[x+(-1)**i*y for x,y in zip(v,w)]
  return v
 ix=tuple(range(6));ray=[[(-1)**j*x for x in minor(ids,ix[:j]+ix[j+1:])]for j in ix]
 return [[a-b for a,b in zip(curve.mul(ray[j],ray[t+3]),curve.mul(ray[t],ray[j+3]))]for j,t in combinations(range(3),2)]
