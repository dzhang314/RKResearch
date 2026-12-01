"""Literal word input; independent simultaneous Hermite reduction of the two forbidden axes."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
import json
from flint import fmpz_mod_mpoly_ctx as FF
from math import comb
D=Path(__file__).resolve().parent;lit=SourceFileLoader('strictCubicLiteral',str(D.parent/'sdirk-eight-depth-eight-central-twin-clocks-distinct/direct.py')).load_module()
def run(p,M,K,data):
 T=FF.get(('g','u','v'),p);g,u,v=T.gens();A=FF.get(('g','u'),p);G,U=A.gens();red=lambda q:T.from_dict({k:int(t)%p for k,t in q.to_dict().items()});sw=lambda q:T.from_dict({(i,k,j):v for(i,j,k),v in q.to_dict().items()});M,K=red(M),red(K)
 for axis in (2,1):
  # Direct Hasse/Taylor jets of K/M at each mark. Use reverse order of the three faces.
  for z,m in [(2,1),(1,2),(0,3)]:
   def jet(Q,j):return sum(int(a)*comb(k,j)*z**(k-j)*G**i*U**l for(i,l,k),a in Q.to_dict().items()if k>=j)
   fa=[jet(M,j)for j in range(m)];hh=[]
   for j in range(m):
    w=jet(K,j)-sum(fa[t]*hh[j-t]for t in range(1,j+1));q,r=divmod(w,fa[0]);assert r.is_zero();hh.append(q)
   w=K-sum(T.from_dict({(i,j,0):int(a)for(i,j),a in q.to_dict().items()})*(v-z)**j*M for j,q in enumerate(hh));K,r=divmod(w,(v-z)**m);assert r.is_zero()
  M=sw(M);K=sw(K)
 assert K.degrees()==(17,3,3)
 # The actual remaindering companions can differ by M times a polynomial. A harmless unit scale can differ too.
 exp=T.from_dict({(i,j,0):a%p for i,j,a in data['coefficients']})*g**14
 for m,n in [(M,K),(sw(M),sw(K))]:
  r=m.resultant(n,2);assert r.degrees()==(56,18,0)and r*exp.leading_coefficient()==exp*r.leading_coefficient()
 print('literal three-slot tensors, reverse face order and full Hermite jets give both complete ordered norm identities modulo',p)
if __name__=='__main__':
 h,_=lit.source();data=json.loads((D/'controls.json').read_text())
 for p in (1009,1013):run(p,h[0],h[3],data)
