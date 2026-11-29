from pathlib import Path
import runpy,json,sys
from fractions import Fraction as Q
from functools import cache
from collections import Counter
C=runpy.run_path(str(Path(__file__).resolve().parent.parent/'dirk12-twelve-scalar-single-internal-gap'/'check.py'))
globals().update({n:C[n] for n in ('outside','ratios','graphs','scalar_numerators','weights','fit_G','row_data','linear','live_trials','partials','nodal','TARGET')})
def run():
 nodes=ratios();edges,cliques=graphs(nodes);mask0=sum(1<<i for i,x in enumerate(nodes) if x<1);mask1=((1<<len(nodes))-1)^mask0
 @cache
 def transformed_bits(p,ur):
  b=pow(ur,-1,p)
  return [1<<((1-b*x.numerator*pow(x.denominator,-1,p))%p) for x in nodes]
 @cache
 def vs(p):return [x.numerator*pow(x.denominator,-1,p)%p for x in nodes]
 @cache
 def node(u,k):return 1-nodes[k]/nodes[u]
 stats=Counter();keep=Counter();cn=Counter();L=[];S=[]
 for i,x in enumerate(nodes):
  for j in range(i+1,len(nodes)):
   if (edges[i]>>j)&1:continue
   B=edges[i]&edges[j]
   if B.bit_count()<8:continue
   p=outside(nodes[j].numerator*x.denominator-nodes[j].denominator*x.numerator)
   for u,v in ((i,j),(j,i)):
    candidates=B & (mask0 if nodes[u]>0 else mask1)
    if candidates.bit_count()<8:continue
    Qbits=None
    for ids in cliques(candidates,8):
     if Qbits is None:
      assert p in TARGET
      residues=vs(p);a=residues[u];Qbits=transformed_bits(p,a);m0=3|(1<<((1-pow(a,-1,p))%p))
     stats[p]+=1;mask=m0+sum(map(Qbits.__getitem__,ids))
     if not nodal(p,mask):continue
     keep[p]+=1
     T=(node(u,v),1-1/nodes[u],*(node(u,k) for k in ids))
     for mirror in (0,1):
      X=(Q(0),Q(1),*(1-z if mirror else z for z in T));H=scalar_numerators(X)
      assert not H[mirror]%p and not H[2]%p
      V=[a//p if k in (mirror,2) else a for k,a in enumerate(H)]
      if not H[1]:cn['zero terminal']+=1;continue
      J=tuple(k for k in range(2,12) if H[k] and V[k]*(p if mirror and k==2 else 1)%outside(V[1])==0)
      if not J:continue
      cn['first live']+=1
      Z=tuple(k for k in range(2,12) if not H[k])
      if Z:S.append((X,J,Z))
      else:live_trials(X,H,J,cn,L)
 print('counts',sorted(stats.items()),sum(stats.values()),'selected',sorted(keep.items()),sum(keep.values()),'chron',cn,'live',len(L),'silent',len(S),flush=True)
 D=partials(cn,L,S)
 D['geom']=dict(stats);D['paid']=dict(keep)
 endcheck(D)
 if len(sys.argv)>1:Path(sys.argv[1]).write_text(json.dumps(D,separators=(',',':'))+'\n')
def endcheck(D):
 assert sum(D['geom'].values())==3990690 and sum(D['paid'].values())==311152
 assert D['counts']=={'first live':127,'live pairs':2502,'live triples':20016}
 assert [len(D[k]) for k in ('live','live-surv','silent','silent-surv')]==[2,2,2,0]
 red=lambda q:q.numerator*pow(q.denominator,-1,229)%229
 for xx,I,h,q in D['live-surv']:
  X=tuple(map(Q,xx));w=weights(X);G=fit_G(X,w,*I[:2],Q(h))
  assert all(not red(w[k]) and not red(G[k]) for k in I)
  V=sorted(set(range(2,12))-set(I),key=lambda k:X[k])
  table=[(str(X[k]),red(1-X[k]),red(w[k]),red(G[k]),red(6*G[k]-w[k]*(1-X[k])**3)) for k in V]
  assert [t[-1] for t in table]==[33,133,147,11,209,113,139]
  for k in V:
   sol,forced=linear(*row_data((1,*I,k),X,w,G))
   assert len(forced)==5 and any(v.denominator%229==0 for v in sol)
  print('rational fourth-row/prime 229 check:',[str(X[k]) for k in I],table)
 print('No paid endpoint-gap ordering survives its fourth proper physical row.')

if __name__=='__main__':run()
