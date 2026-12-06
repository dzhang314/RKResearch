"""Exact short-tree ordinary order certificate and optional embedded output."""
from reconstruct import *
from collections import Counter
from importlib import util
def cert(data):
 r,T=load(data);f=F(r);A,b=T;c=clocks(r,T);n=len(b);p=10;q=6
 Qsites=[i for i,v in enumerate(b)if any(v)]
 assert all(f.dot(b,[f.power(x,k)for x in c])==f.c(Q(1,k+1))for k in range(p))
 F0=tuple(row+(f.zero,)*(n-i)for i,row in enumerate(A));Drows=[];Dinfo={}
 for a in range(3):
  bc=[f.mul(v,f.power(x,a))for v,x in zip(b,c)]
  d=tuple(f.sub(f.dot(bc,col),f.scale(f.mul(b[j],f.sub(f.one,f.power(c[j],a+1))),Q(1,a+1)))for j,col in enumerate(zip(*F0)))
  J=[i for i,v in enumerate(d)if any(v)];Dinfo[str(a)]=J
  if a==0:assert not J
  assert set(J)<=set(Qsites)
  for k in range(p-a-1):assert f.dot(d,[f.power(x,k)for x in c])==f.zero
  Drows.append(d)
 D=G.lcm(*(Q(x).denominator for row in A+(b,)for a in row for x in a))
 def cv(a):return tuple(G.mpz(x*D)for x in a)
 R=[[(j,cv(a))for j,a in enumerate(row)if any(a)]for row in A];one=(r.one,)*n
 @cache
 def av(t):return tuple(r.sum(r.mul(a,v[j])for j,a in row if any(v[j]))for row in R for v in [phi(t)])
 def phi(t):return one if not t else tuple(r.prod(a)for a in zip(*(av(u)for u in t)))
 C=Counter();c0=list(map(cv,c))
 for k in range(1,8):
  y={i:f.power(c0[i],k)for i in Qsites}if k<=6 else {}
  for t in trees(k):
   v=av(t)
   for i,u in y.items():assert r.scale(v[i],fac(t))==u,(k,i,t);C['stage']+=1
   if k==7:assert f.dot(Drows[1],v)==f.zero,(k,t,'backward');C['d1Extension']+=1
  print('short tree',k,len(trees(k)),flush=True)
 Z=dict(order=10,stageExtensionOrder=6,shortTreeCutoff=7,outputSites=Qsites,activeBackwardRows=Dinfo,exactChecks=dict(C))
 return f,T,c,phi,D,Z
if __name__=='__main__':
 from core import gzread
 D=gzread('exact-tables.json.gz');k,z=next(iter(D.items()));f,T,c,phi,n,C=cert(z)
 dump('certificate.json',C);print('ordinary p10 sufficient certificate passed',C,flush=True)
 p=Path(__import__('feagin').__file__).parent/'interval-profile.py';sp=util.spec_from_file_location('ip',p);M=util.module_from_spec(sp);sp.loader.exec_module(M)
 P=M.profile(z);P['family']='Baker-Dormand';P['group']='published-family-member';gzwrite('scores.json.gz',{k:P});print('principal intervals',P['conventionalNorms'],P['relativeNorms'],P['provenNonzeroPrincipalCount'],flush=True)
