"""Arbitrary original ordered carrier pivots; no inverse of W, det(B), a denominator, or a physical weight."""
from rows import *
def matrices(g,u,v,A,D):
 E,O=[],[]
 for z,(a,d),Q in [(u,A,E),(v,D,O)]:
  h=s.o.head(g,z);Q.extend([s.o.N(h,g),[d*j-a*(h[i]if i<len(h)else 0)for i,j in enumerate(s.o.C(h))]])
 return [[[s.o.integral(f(e),w)for e in E]for w in O]for f in [lambda x:x,s.o.C,lambda y:s.o.N(y,g)]]
def usable(b,k,t,A,red=lambda x:x):
 pd=[]
 for w in (0,1):
  co=[]
  for i in (0,1):
   for j in (0,1):
    def pair(B):return red(t[0][i]*B[1][j]-t[1][i]*B[0][j])if w==0 else red(t[i][0]*B[j][1]-t[i][1]*B[j][0])
    n,d=pair(k),pair(b)
    if not n.is_zero()or not d.is_zero():co.append((n,d))
  pd.append(co)
 rho=[(red(t[i][1]),red(A[1]*t[i][0]))for i in (0,1)];rho=[a for a in rho if any(not z.is_zero()for z in a)]
 return pd,rho
def result(p,g,u,v,A,D,red=lambda x:x,custom=None):
 b,k,t=matrices(g,u,v,A,D)if custom is None else custom;pd,rs=usable(b,k,t,A,red)
 if not all(pd)or not rs:return None
 solved=pd[0][0],pd[1][0],rs[0];vec=rawinc(p,g,u,v,A,D,solved=solved)[0]
 return [red(r)for r in vec]
