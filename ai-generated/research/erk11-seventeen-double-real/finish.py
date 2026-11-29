from model import *
def equations(xs,Q):
 e,p=model(xs[:7],Q)
 return e+[bush(*p,Q(1,2),xs[7],Q)],p
def lift(q,Q):
 return q[:1]+[Q(0)]*5+q[1:7]+[q[7]/Q(2)]*2+q[8:]
def wt(q,k,gm,gap,Q):
 v=lift(q,Q);dif=gm[k]/(Q(2)*gap);v[12]=v[12]-dif;v[13]=v[13]+dif;return v
def card(S,Q):
 p=[polynomial(S[:i]+S[i+1:],Q)for i in range(len(S))]
 return p,[Q(1)/ev(v,s)for v,s in zip(p,S)]
def adopt(S,x,A,theta,B,gm,gap,ix,Q):
 Z=Q(0);O=Q(1);n=len(A)
 pol,om=card(S,Q);h=lift([oi*ev(p,x)for oi,p in zip(om,pol)],Q)
 S1=S+[x];pol1,om1=card(S1,Q)
 new=[wt([oi*cardinal(p,k,Q)for oi,p in zip(om1,pol1)],k,gm,gap,Q)for k in [1,2,3]]
 eta=B[1][ix]/new[0][-1]
 row=[sum((h[i]*A[i][j]for i in range(j+1,n)),Z)+eta*theta[j]for j in range(n)]
 delta=[-v for v in h]+[O]
 return S1,A+[row],delta,new
def build(xs,Q):
 _,(A,B,theta,sg,S,G,gm,gap,actL,cs)=model(xs[:7],Q,True)
 Z=Q(0);O=Q(1);x=Q(1,2);y=xs[7]
 S1,A15,th15,B15=adopt(S,x,A,theta,B,gm,gap,13,Q)
 S2,A16,th16,B16=adopt(S1,y,A15,th15,B15,gm,gap,14,Q)
 p=B16[0];c=[sum(ai,Z)for ai in A16];ids=[0,6,7,8,9,10,11,12,13,14,15]
 b=[p[i]/(O-c[i])if i in ids else Z for i in range(16)];bf=O-sum(b,Z)
 row=[(p[j]-sum((b[i]*A16[i][j]for i in range(j+1,16)),Z))/bf for j in range(16)]
 return A16+[row],b+[bf],[(A,B,theta),(A15,B15,th15),(A16,B16,th16)],(S2,G,gm,gap,actL,cs,sg)
