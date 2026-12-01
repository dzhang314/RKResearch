"""The literal three-site scalar determinant, constant five-profile minor and its exact mixed coefficients."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
from flint import fmpz_poly as Z
from itertools import permutations
from math import prod,factorial
import json,sys
D=Path(__file__).resolve().parent
ops=SourceFileLoader('longOriginalRankWords',str(D.parent/'sdirk-eight-depth-eight-long-ordinary-finite-diagonals/symbolic.py')).load_module()
def det(tab):
 m=len(tab);return sum((-1)**sum(t[i]>t[j]for i in range(m)for j in range(i+1,m))*prod(tab[i][j]for i,j in enumerate(t))for t in permutations(range(m)))
def shapes():
 I=Z([1]);O=Z([]);x=Z([0,1]);spin=lambda l,s:ops.q.spin(l,s,I);n2=spin([I],'NN');p=spin(n2,'N');q=[a-(1+x)*b for a,b in zip(spin(n2,'C'),n2+[O])]
 ar=[p,q,spin(p,'N'),spin(q,'N'),spin(q,'C')];ar=[[Z(v)for v in z]+[O]*(5-len(z))for z in ar];assert det(ar)==-8;out=[]
 for mask in range(8):
  mat=[[int(z[mask//(2**[1,3,4].index(i))%2 if i in(1,3,4)else 0])for z in row]for i,row in enumerate(ar)];out.append(det(mat))
 assert [sum(z for i,z in enumerate(out)if i.bit_count()==k)for k in range(4)]==[-8,0,0,0]
 return out,[[list(map(int,z))for z in row]for row in ar]
def run():
 g,v=ops.g,ops.v;h=ops.q.head(g,v)
 def W(w):return sum(n*(40320//factorial(i+1))for i,n in enumerate(ops.q.spin(h,w,g)))
 K=[[W(i+j+'NNN')for j in 'NCI']for i in 'NCI'];d=det(K);D9=ops.factors()[0]['D9'];assert d==-21504*g**4*v**3*(v-1)**2*(v-2)*D9;assert ops.det(0,2)==W('NNNNN')*d
 out,ps=shapes();print('exact long3--5 determinant = -21504 gamma^4 v^3 (v-1)^2 (v-2) D9; raw two-coefficient minor equals L times this determinant')
 print('five opposite short delayed profiles: mixed coefficient determinants',out,'; their full polynomial is -8')
 p=D/'profiles.json';z=dict(terms=out,rows=ps)
 if '--emit'in sys.argv:p.write_text(json.dumps(z,separators=(',',':'))+'\n')
 else:assert z==json.loads(p.read_text())
if __name__=='__main__':run()
