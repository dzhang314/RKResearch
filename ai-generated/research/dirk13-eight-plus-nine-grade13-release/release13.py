import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'dirk13-eight-plus-nine-real12'))
from actual import *
def trial(s,t):
 A,b,c=actual(s,t)
 ff,ee,N,G,W,U,x,w=evalf(D(s),D(t),keep=True)
 N=[[v.q for v in row]for row in N];G=[q.q for q in G];W=[[q.q for q in r]for r in W];x=[q.q for q in x];y=[1-q for q in x];w=[q.q for q in w]
 B0=[q.q for q in U[0]];S=[2*h*(3*xx*xx-5*s*xx+3*s*s/2)for h,xx in zip(B0,x)]
 Vv=[*W[:5],G,[u*v for u,v in zip(y,G)]]
 a=Mat([[v[i]for i in range(1,8)]for v in Vv]).solve(Mat([[-v[8]]for v in Vv]));a1=[B(0)]+list(a)+[B(1)];b1=[-S[1]/S[0],B(1)]+[B(0)]*7
 # Full input row functional on all seventeen coordinates: b1·(z_new−E D z_old).
 D0=[[liftq(q)/s**k for q in row]for k,row in enumerate(old.DD)]
 eb=[sum(v*xx**k for v,xx in zip(b1,x))for k in range(6)]
 phys=[-sum(q*D0[k][j]for k,q in enumerate(eb))for j in range(8)]+b1;aa=[B(0)]*8+a1
 cs=[v**6 for v in c]
 raw=91*sum(wi*xx**5*sum(z*q for z,q in zip(row,cs))for wi,xx,row in zip(b,c,A))-1
 deriv=91*sum(v*x**5*h for v,x,h in zip(b,c,aa))*sum(u*q for u,q in zip(phys,cs))
 assert 0 not in deriv;la=-raw/deriv
 Ag=[[z+la*h*u for z,u in zip(row,phys)]for row,h in zip(A,aa)]
 wg=[W[4],[u*v for u,v in zip(y,G)]]
 test=[sum(v*xx**4*h for v,xx,h in zip(dual(N,z),x,B0))-(sum(v*xx**4*h for v,xx,h in zip(W[5],x,B0))/5 if i==0 else 0)for i,z in enumerate(wg)]
 assert all(0 not in q for q in test)
 print('c^5 A(c^6) normalization raw, slope, repair; invariant J4,H1 x⁴B',*(z.str(12)for z in [raw,deriv,la,*test]),flush=True)
 replay(Ag,b,c,exhaust=True)
if __name__=='__main__':
 for s,t in [('0.3972518756858377','.5627747478357098'),('.6180126413605682','.48345294461252725')]:
  trial(*cert(s,t,'1e-61'))
