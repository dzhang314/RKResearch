"""Build the complete two-sided closure with every normalized generator and pullback exposed."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'sdirk-nine-thirteen-dual-axis-native'))
from closure import Bank,Proof,F,e,o,flat,dot,same,nbytes,mag
from collections import defaultdict,Counter
from time import monotonic
class Ledger(Proof):
 def __init__(self,b):super().__init__();self.b=b;self.guards=Counter()
 def put(self,kind,n,lhs,rhs):
  self.guards[kind]+=1;self.pay(kind+'_'+str(n),lhs+rhs)
 def right_coeffs(self,who,v):
  bs=self.b.bs;di={};h=0
  for s in bs:
   if s.dim==1:di[h,h]=v[h];h+=1
   else:
    x,y=v[h:h+2];di[h,h]=x;di[h+1,h]=y
    di[h,h+1]=self.named(who+'_mixed_'+str(h),[(-1,s.p,y)])
    di[h+1,h+1]=self.named(who+'_sum_'+str(h),[(1,e,x),(1,s.s,y)])
    h+=2
  di[13,13]=v[-1];return di
 def all(self):
  b=self.b;ix=range(14);ids=range(13);low=b.lo;hi=b.hi;M=self.M={};MA=self.MA={};av=self.av={};self.adj={}
  for n in range(1,5):
   for j,x in enumerate(low[n]):
    S=f'{n}_{j}';a=[self.named('forward_'+S+'_'+str(i),[(n,c,v)for c,v in zip(row,x)])for i,row in enumerate(b.A)]+[x[-1]];av[n,j]=a
    M[n,j]=self.right_coeffs('mul_'+S,x);MA[n,j]=self.right_coeffs('amul_'+S,a)
    self.put('small_output',S,[(n,w,v)for w,v in zip(b.w,x)],[(-1,x[-1],e)])
  for n in range(2,10):
   jj=0
   for i in range(1,5):
    k=n-i
    if not 1<=k<=4:continue
    for a,x in enumerate(low[i]):
     for j,y in enumerate(low[k]):
      S=f'{n}_{i}_{a}_{j}';ma=MA[k,j];src=[[(1,v,x[h])for (r,h),v in ma.items()if r==p]for p in ix]
      if n<=4:
       c=b.lfits[n][1][jj]
       for p in ix:self.put('small_join',S+'_'+str(p),src[p],[(-1,coef,v[p])for coef,v in zip(c,low[n])])
      else:
       y=[self.named('boundary_vec_'+S+'_'+str(p),s)for p,s in enumerate(src)];assert same(y,b.primitive[n][jj])
       for l,L in enumerate(hi[n]):self.put('boundary',S+'_'+str(l),[(1,c,d)for c,d in zip(y,L)],[])
      jj+=1
  for n in range(5,10):
   tags,pool=b.pools[n];cs=b.fits[n]
   for j,tag in enumerate(tags):
    S=f'{n}_{j}'
    if tag==('output',):forms=[[(n,x,e)]for x in b.w]+[[(-1,e,e)]]
    else:
     m,k,a,l,orient=tag;L=hi[m][l];v=low[k][a]
     ma=(M if orient else MA)[k,a];raw=[[(1,L[h],mv)for(h,r),mv in ma.items()if r==p]for p in ix]
     if not orient:forms=raw
     else:
      y=[self.named('adj_'+S+'_'+str(i),z)for i,z in enumerate(raw[:-1])];self.adj[n,j]=y
      forms=[[(n,c,d)for c,d in zip(y,col)]for col in zip(*b.A)]+[raw[-1]]
    assert same([sum((d*a*c for d,a,c in ts),o)for ts in forms],pool[j])
    for p,z in enumerate(forms):self.put('dual_'+('source'if tag==('output',)else 'join'),S+'_'+str(p),z,[(-1,c,v[p])for c,v in zip(cs[j],hi[n])])
  return self
if __name__=='__main__':
 t=monotonic();L=Ledger(Bank().build()).all();by=defaultdict(int);atoms=defaultdict(int)
 for nm,v in L.gates:
  id0=nm.rsplit('_',1)[0].split('_')[0];by[id0]+=1
 print('all exact physical generator conditions, by role',sorted(L.guards.items()))
 print('nontrivial product gates by family',sorted(by.items()),'all',len(L.gates),'K×K products',sum(len(z)for _,z in L.gates))
 print('unique original tower atoms',len(L.tab),'hex upper bytes',sum(map(nbytes,L.tab)),'maximum individual bit length',max(map(mag,L.tab)),'seconds',round(monotonic()-t,2))
