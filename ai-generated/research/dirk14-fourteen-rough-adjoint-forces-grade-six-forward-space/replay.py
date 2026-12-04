from pathlib import Path
from contextlib import redirect_stdout
from io import StringIO
import hashlib,sys
prev=Path(__file__).resolve().parents[1]/'dirk14-twenty-paid-seventh-size-seven-defect-real-order-thirteen'
assert hashlib.sha256((prev/'SHA256SUMS').read_bytes()).hexdigest()=='6ede5f1fc3bb5cc573f7eb643495455edd8c534b6999a5c86d57b18c1a543a24'
for line in (prev/'SHA256SUMS').read_text().splitlines():
 digest,name=line.split();assert hashlib.sha256((prev/name).read_bytes()).hexdigest()==digest
sys.path.insert(0,str(prev))
from varfull import sol,dp,cp,O,Z,M,P,av,nz,zero
def replay(case):
 with redirect_stdout(StringIO()):c,b,f,g,h,a,Q,de=sol(case)
 d,z=Q['d'],Q['rb'];y=[(1-t)/d for t in c]
 def rev(k):
  w=[v*t**k for v,t in zip(b,y)]
  return [sum((w[i]*a[i][j]for i in range(20)),Z)-d*b[j]*y[j]**(k+1)/(k+1)for j in range(20)]
 bg=[B*t for B,t in zip(b,g)];r=rev(2);r5=rev(5);nz(bg[2]);u=r[2]/bg[2];nz(u);zero([v-u*t for v,t in zip(r,bg)])
 cs=[cp(c,j)for j in range(8)];fg=[cp(c,j)for j in range(4)]+[[O/nz(t-z)for t in c]];rows=[[s*B for s,B in zip(rr,bg)]for rr in fg]
 idx=[2,3,4,5,6];A=M([[v[i]for v in rows]for i in idx]);k=A.solve(M([[r5[i]]for i in idx])).entries();nz(k[-1]);zero([r5[i]-dp(k,[v[i]for v in rows])for i in range(20)])
 U=[[B*t for B,t in zip(b,p)]for p in cs]+[[B*t for B,t in zip(bg,p)]for p in cs[:5]]+[rows[-1]]
 cap=list(range(6,20));gram=M([[q[i]for i in cap]for q in U]);s0=nz(gram.det());V=[[w*t for w,t in zip(g,p)]for p in cs[:4]]
 zero([dp(q,v)for q in U for v in V]);rank=nz(M([[v[i]for v in V]for i in idx[:4]]).det())
 for i in range(20):
  if i==1:assert b[i].is_zero()
  else:nz(b[i])
 for i in range(20):assert a[0][i].is_zero()and c[0].is_zero()
 print('case',case,'genuine degree-three row coefficient',u.str(14),'genuine inverse-pole coefficient at cost six',k[-1].str(14))
 print('weighted restriction determinant',s0.str(13),'four cubic mark columns determinant',rank.str(13),'weighted nonorigin coordinates',18,'test rank',14,'nullity',4)
if __name__=='__main__':
 for case in range(2):replay(case)
