from old_source import old_physical
from raw_bound import solve,arb,nz,nznear
from itertools import combinations
from math import prod
def build(emit=False):
  H,d=solve();F,D,contr,ids,old=old_physical()
  c=H['c'];T=H['T'];e=H['e'];M=H['M'];lam=H['lam'];L=H['L'];K=d['K6'];ww=H['ww'];G=H['payout'];V=[[v/l for v,l in zip(p,lam,strict=True)]for p in G];O=arb(1);Z=arb(0)
  ev,integ,ip,dot,mul=map(H.get,['eval','integ','ip','dot','mul'])
  nz(H['k']);nz(H['ep']);nz(H['chi']);nz(H['disc'])
  assert min(abs(x-y).lower()for x,y in combinations(H['sites'],2))>arb('.025')
  assert all(abs(m)>arb('.0005') for m in ww)
  assert all(abs(t)>arb('.025')for t in e[:6])
  for i,cl in enumerate(c[:6]):
    nznear(ev(H['R'],cl));nz(ev(H['Q'],cl))
  nz(ev(H['U'],old[3]));nznear(c[4]-old[3]);nznear(e[6]);assert H['payout'][2] and nz(ip(L[2][1:],H['U']))
  for r in range(12):nznear(sum(v*x**r for v,x in zip(ww,H['sites'],strict=True))-O/(r+1))
  eps=sum(v*x**12 for v,x in zip(ww,H['sites'],strict=True))-O/13
  nznear(eps-ip(K[1:],H['Q']));nz(eps)
  for i,L0 in enumerate(L):
    for j in range(6 if i<2 else 5):nznear(dot(G[i],[x**j for x in c])-integ([Z]*j+L0))
    for j in range(4 if i<2 else 3):nznear(dot(G[i],[x**j*v for x,v in zip(c,e,strict=True)]))
  for j in range(4):nznear(dot(H['KW'],[x**j*v for x,v in zip(c,e,strict=True)]))
  N=[[M[j][i]*lam[i]/lam[j]for i in range(7)]for j in range(7)]
  for j in range(7):
    for i in range(j,7):assert N[j][i]==Z
  nz(N[5][4]);assert any(0 not in p for p in N[4][:4])
  A=F[:];b=[Z]*12
  for i,w in zip(ids,ww[:6],strict=True):b[i]=w
  b[9]-=lam[4];b+=lam;assert b[9]>0 and lam[4]<0
  for i,x in enumerate(c):
    extra=[V[j][i]-ev(L[j],x)for j in range(3)]
    rr=[integ(p,x)-sum(N[i][j]*ev(p,c[j])for j in range(i))+sum(extra[t]*contr[t][k]for t in range(3))for k,p in enumerate(zip(*D,strict=True))]
    A.append(rr+N[i][:i]);nznear(sum(A[-1])-x)
  assert [len(p)for p in A]==list(range(19))
  for j,p in enumerate(A):
    for q in A[:j]:assert any(0 not in t-u for t,u in zip(p+[Z]*(19-len(p)),q+[Z]*(19-len(q)),strict=True))
  eta=[w*u for w,u in zip(lam,e,strict=True)]
  ds=[[sum(lam[j]*T[j]**r*N[j][i]for j in range(7))-lam[i]*T[i]**(r+1)/(r+1)for i in range(7)]for r in range(4)]
  en=[sum(eta[j]*N[j][i]for j in range(7))for i in range(7)]
  et=[sum(eta[j]*T[j]*N[j][i]for j in range(7))for i in range(7)]
  for i in range(7):
    nznear(ds[0][i]);nznear(ds[1][i]-eta[i]);nznear(ds[2][i]-eta[i]*H['A'][i]);nznear(en[i]-eta[i]*H['B'][i])
  PC=[[ev(K,x)for x in c],*V[:2]]
  nz(PC[0][0]*PC[1][1]-PC[0][1]*PC[1][0])
  for p in PC:nznear(dot(ds[3],p));nznear(dot(et,p))
  # First genuine order-12 reverse degree obstruction: ratio must have degree at most two.
  third=sum((ds[3][i]/eta[i])/prod(c[i]-c[j]for j in range(4)if j!=i)for i in range(4))
  assert arb('1.17')<third<arb('1.19')
  if emit:
    print("19 distinct literal strictly explicit rows and a signed raw contact at physical stage 17; all twelve pooled scalar masses nonzero.")
    print("All 4 lower, 3 upper and 4 scalar direct marks; 5/4 primitive moment degrees; rank-two original discrepancy.")
    print("The two physical compatibility residuals vanish by construction. d0, d1, d2, first-adjoint reverse equation, and both size-seven pair constraints.")
    print("The nonzero normalized third divided difference of d3, on four actual raw sites:",third.str(12))
  return A,b,dict(c=c,alpha=eta,ds=ds)
if __name__=='__main__':build(True)
