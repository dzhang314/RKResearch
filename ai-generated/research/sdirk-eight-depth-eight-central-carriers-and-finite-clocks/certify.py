from pathlib import Path
from importlib.machinery import SourceFileLoader
from flint import fmpz_mpoly_ctx as ZZ,fmpz_poly as Z,nmod_poly as F
from itertools import combinations
from functools import reduce
import sys,json,hashlib
D=Path(__file__).resolve().parent;R=D.parent/'sdirk-eight-depth-eight-double-three-five-finite-diagonals';q=SourceFileLoader('centralFiniteInput',str(R/'cuts.py')).load_module()
def ar(q):return list(map(int,q))
def sha(f):return hashlib.sha256(repr(ar(f)).encode()).hexdigest()
def run():
 g=Z([0,1]);P=[q.theta(4,g,u)for u in [3,4]];P=[h//h.content()for h in P];assert [w.degree()for w in P]==[204,204]and P[0].gcd(P[1])==g**36
 T=ZZ.get(('g','u','v'));gg,u,v=T.gens();w=q.q.central('NNN',gg,u,v);U=ZZ.get(('g','u'));C=[U.from_dict({(i,j):a for(i,j,k),a in w.to_dict().items() if k==l})for l in range(4)];print('true Theta_4 sections 3,4; degrees 204/204, original primitive gcd g^36')
 rr=[]
 for a,b in combinations(C,2):
  h=a.resultant(b,1);d=h.to_dict();rr.append(Z([d.get((i,0),0)for i in range(h.degrees()[0]+1)]))
 rr=[h//h.content()for h in rr];assert reduce(lambda a,b:a.gcd(b),rr)==g**7;print('original v-coefficient degrees',[c.degrees()for c in C],'six u-resultant degrees',[h.degree()for h in rr],'; primitive gcd = g^7')
 data={'theta':[sha(w)for w in P],'cubic':[sha(w)for w in rr],'units':[]}
 for p in [1009,1013]:
  rq=[F(ar(f//g**7),p)for f in rr];x=F(ar(P[0]//g**36),p);y=F(ar(P[1]//g**36),p);assert x.degree()==y.degree()==168 and x.gcd(y).is_one();z=rq[0]
  for k in range(1,100):
   t=sum((k**i*b for i,b in enumerate(rq[1:])),F([],p))%z
   if t.gcd(z).is_one():break
  else:raise AssertionError('no separator')
  data['units'] +=[[p,ar(x),ar(y)],[p,ar(z),ar(t)]];print('p',p,'complete modular controls for both original gcds; cubic combination ell',k)
 f=D/'controls.json'
 if '--emit'in sys.argv:f.write_text(json.dumps(data,separators=(',',':'))+'\n')
 else:assert data==json.loads(f.read_text())
if __name__=='__main__':run()
