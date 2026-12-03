"""Direct target/projection checks, no claimed high-order fixture."""
from fractions import Fraction as F
from math import prod
def dot(a,b):return sum(x*y for x,y in zip(a,b,strict=True))
for k in range(5):
 for y in range(5):
  if k==y:continue
  T=[F(2,7),F(3,5),F(4,9),F(7,6),F(-2,5)];T += [T[k],F(0)]
  nodes=[1-h for h in T[:5]];J=[i for i in range(5)if i!=y]
  S=[prod(c-d for j,d in enumerate(nodes)if j!=i)for i,c in enumerate(nodes)]
  K=[(c-nodes[y])*(c+2) for c in nodes]
  gamma=[(c-nodes[y])/(K[i]*S[i])if i!=y else F(-5,7)for i,c in enumerate(nodes)]
  newD=[K[i]/(c-nodes[y])if i!=y else 1/(gamma[i]*S[i]) for i,c in enumerate(nodes)]
  assert all(g*d==1/s and K[i]==newD[i]*(nodes[i]-nodes[y]) for i,(g,d,s)in enumerate(zip(gamma,newD,S,strict=True)))
  N=[[F(3*i+j+2,11)if j<i else F(0)for j in range(7)]for i in range(7)]
  N[5]=N[k][:];N[5][y]+=F(7,13)
  eta=[F(0)]*7;eta[k]=-1;eta[5]=1
  left=lambda a:[dot(a,col)for col in zip(*N,strict=True)]
  g=left(eta);assert all(v==0 for i,v in enumerate(g)if i!=y)and g[y]==F(7,13)
  delta=left(g);assert delta==[g[y]*v for v in N[y]] and all(delta[i]==0 for i in (y,5,6))
  f=[F(i+4,17)for i in range(7)];f[y]=0
  zz=next((i for i in J if delta[i]),None)
  if zz is not None:f[zz]-=sum(delta[i]*f[i]for i in J)/delta[zz]
  f[5]=f[k];out=[dot(row,f)for row in N]
  assert out[5]==out[k] and out[y]==0 and all(out[i]==sum(N[i][j]*f[j]for j in J)for i in J)
  for zero in (False,True):
   lam=[F(2),F(-3),F(4),F(5),F(-7)];lam +=[-lam[k]if zero else 2*lam[k],F(3)]
   mu=lam[:5];mu[k]+=lam[5]
   for j in (1,2,3,4):
    assert sum(m*t**j*v for m,t,v in zip(lam,T,out,strict=True))==sum(mu[i]*T[i]**j*out[i]for i in J)
print("One old contact and a separate offsite twin: the removable divided value and both chronological support transfers verified.")
print("All 20 distinct placements; four actual nonterminal projected sums, each with both zero and nonzero ordinary twin pool.")
