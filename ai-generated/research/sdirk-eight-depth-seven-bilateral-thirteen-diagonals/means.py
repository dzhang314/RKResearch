from pathlib import Path
from importlib.machinery import SourceFileLoader
from flint import fmpz_poly as Z,fmpz_mpoly_ctx as MC
from itertools import combinations
R=Path(__file__).resolve().parent.parent/'sdirk-eight-ten-stage-depth-seven-finite-real-diagonals'
m=SourceFileLoader('pay',str(R/'word_matrix.py')).load_module();S=(2,3,4,5);C=MC.get(('g','x','y'));g,x,y=C.gens()
def pol(f):return C.from_dict({(i,0,0):int(a) for i,a in enumerate(f) if a})
X=[x,3*x-g,3*y+g-1,y];D=[1,2,2,1];F=[]
for l,r in [([0],[2]),([0],[3]),([1],[3]),([0],[2,3]),([0,1],[3])]:
 a=0
 for mask,v in m.covariance(S,l,r).items():
  u=pol(v)
  for j in l+r:u*=X[j] if mask>>j&1 else D[j]
  a+=u
 F.append(a)
print('eq',[[max(k[i] for k in u.to_dict()) for i in range(3)] for u in F]);L=[]
for i,j in combinations(range(len(F)),2):
 z=F[i].resultant(F[j],2)
 if z.is_zero():continue
 L.append(z)
G=m.projection(S)[-1]
for i,j in combinations(range(len(L)),2):
 a=L[i].resultant(L[j],1)
 if a.is_zero():continue
 d=a.to_dict();assert all(k[1:]==(0,0) for k in d);q=Z([d.get((k,0,0),0) for k in range(1+max(k[0] for k in d))]);G=G.gcd(q)
import json
old=json.loads((R/'candidates.json').read_text())
wanted=Z([1])
for n,ex in [('g',24),('L',3),('d5',1),('d7',2),('d17',2),('d28',1)]:wanted*=Z(old['factors'][n])**ex
assert G==wanted*G.content() or G==-wanted*G.content()
print('all raw projected gcd factors: g^24 L^3 d5 d7^2 d17^2 d28')
