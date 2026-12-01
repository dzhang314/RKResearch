"""Exact positive/negative Leibniz sums, split into the four polynomial coefficients."""
from pathlib import Path
from itertools import permutations
from math import prod
import json,sys
D=Path(__file__).resolve().parent;data=json.loads((D/'profiles.json').read_text());s='module\n\npublic import Init\n\n@[expose] public section\nnamespace RKCert.Portable.SDIRK8DepthEightLongThreeSite\n\n';proof=[]
for mask in range(8):
 m=[]
 for i,row in enumerate(data['rows']):
  k=(mask//(2**[1,3,4].index(i)))%2 if i in(1,3,4)else 0;m.append([r[k]if len(r)>k else 0 for r in row])
 parts=[[],[]];ans=0
 for p in permutations(range(5)):
  v=[m[i][p[i]]for i in range(5)];w=(-1)**sum(p[i]>p[j]for i in range(5)for j in range(i+1,5))*prod(v)
  if not w:continue
  ans+=w;parts[w<0].append('('+' * '.join(str(abs(t))for t in v)+')')
 assert ans==data['terms'][mask]
 for raw,label in zip(parts,['p','n']):s+='def '+label+str(mask)+' : Nat := '+' + '.join(raw or ['0'])+'\n'
for k in range(4):
 ids=[str(i)for i in range(8)if i.bit_count()==k];proof.append('('+'+'.join('p'+i for i in ids)+('+8'if not k else '')+' == '+'+'.join('n'+i for i in ids)+')')
s+='\ntheorem fullPolynomialCoefficients : ('+' && '.join(proof)+') = true := by decide\n\nend RKCert.Portable.SDIRK8DepthEightLongThreeSite\n\n#print axioms RKCert.Portable.SDIRK8DepthEightLongThreeSite.fullPolynomialCoefficients\n'
p=D.parents[1]/'lean/RKCert/ReviewedNative/SDIRK8DepthEightLongThreeSite.lean'
if '--emit'in sys.argv:p.write_text(s)
else:assert p.read_text()==s
print('all four polynomial determinant coefficients, by the eight complete mixed-block determinants')
