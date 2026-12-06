"""Short exact certificate for Curtis chart with repeated quadrature clocks.

All nonzero output rows have stage extension order q=6. D0=0; D1,D2
split into equal-clock zero-sum groups supported on those output rows.
The 48 exact d1 A Phi contractions at grade seven supply the only
remaining backward identities. See CONSTRUCTION.md.
"""
from reconstruct import *
from collections import Counter,defaultdict
import importlib.util
def certify(z):
 r,T=load(z);f=F(r);A,b=T;c=clocks(r,T);s=len(b);p=z['order'];q=6
 Qsites=[i for i,v in enumerate(b)if any(v)]
 assert all(f.dot(b,[f.power(x,k)for x in c])==f.c(Q(1,k+1))for k in range(p))
 groups=defaultdict(list)
 for i,x in enumerate(c):groups[x].append(i)
 full=tuple(row+(f.zero,)*(s-i)for i,row in enumerate(A))
 need={};row_info={};dr=[]
 for a in range(p-q-1):
  ba=[f.mul(v,f.power(x,a))for v,x in zip(b,c)]
  d=tuple(f.sub(f.dot(ba,col),f.scale(f.mul(b[j],f.sub(f.one,f.power(c[j],a+1))),Q(1,a+1)))for j,col in enumerate(zip(*full)))
  dr.append(d);active=[]
  for ix in groups.values():
   J=tuple(i for i in ix if any(d[i]))
   if not J:continue
   assert f.sum(d[j]for j in J)==f.zero,(a,J,'backward clock-group sum')
   assert len(J)>=2
   assert set(J)<=set(Qsites)
   for j in J[1:]:
    pair=J[0],j;need[pair]=max(need.get(pair,0),min(q,p-a-2))
   active.append(J)
  row_info[str(a)]=active
  if a==0:assert not active
 # Verify actual stage extensions with exact integer scaling.
 D=G.lcm(*(Q(x).denominator for row in A+(b,)for a in row for x in a))
 def cv(a):return tuple(G.mpz(x*D)for x in a)
 R=[[(j,cv(a))for j,a in enumerate(row)if any(a)]for row in A]
 one=(r.one,)*s;C=[cv(v)for v in c]
 @cache
 def av(t):
  v=one if not t else tuple(r.prod(a)for a in zip(*(av(u)for u in t)))
  return tuple(r.sum(r.mul(a,v[j])for j,a in row if any(v[j]))for row in R)
 counts=Counter();N=max([q+1]+list(need.values()));start=time.monotonic()
 for n in range(1,N+1):
  target=[f.power(C[i],n)for i in Qsites] if n<=q else []
  for t in trees(n):
   v=av(t)
   if n<=q:
    for i,x in zip(Qsites,target):
     assert r.scale(v[i],fac(t))==x,(i,n,t,'stage order')
     counts['stage']+=1
   # Only d_1 may see a child of order q+1=7. For |t|=8,
   # t must then be its extension. Check the complete row contraction.
   if n==q+1:
    z0=f.dot(dr[1],v)
    assert z0==f.zero,('d1-extension',t)
    counts['d1Extension']+=1
   for (i,j),m in need.items():
    if n<=m:
     assert v[i]==v[j],(i,j,n,t,'matching ext')
     counts['pair']+=1
  print('Curtis short trees',n,len(trees(n)),'seconds',round(time.monotonic()-start,1),flush=True)
 return dict(order=p,stageExtensionOrder=q,outputSites=Qsites,activeBackwardGroups=row_info,matchingExtensionThrough={f'{i}/{j}':m for (i,j),m in need.items()},shortTreeCutoff=N,exactChecks=dict(counts),commonDenominatorBitLength=D.bit_length())
if __name__=='__main__':
 D=json.load(open('exact-tables-curtis.json'));C={};S={}
 spec=importlib.util.spec_from_file_location('ip',Path(__import__('feagin').__file__).parent/'interval-profile.py');P=importlib.util.module_from_spec(spec);spec.loader.exec_module(P)
 for k,z in D.items():
  C[k]=certify(z);dump('symmetry-certificate-curtis.json',C)
  print('Curtis exact certificate',C[k],flush=True)
  P0=P.profile(z);P0['family']='Curtis';P0['group']='published-family-member'if 'nearby'in k else 'published';S[k]=P0;gzwrite('scores-curtis.json.gz',S)
  print('Curtis principal',P0['relativeNorms'],P0['conventionalNorms'],P0['provenNonzeroPrincipalCount'],flush=True)
