"""Reconstruct the six integral physical f-versus-J determinants and three
different unit identities; no modular specialization or float arithmetic."""
from importlib.machinery import SourceFileLoader
from itertools import combinations
from pathlib import Path
from flint import fmpq_poly as Q,fmpz_poly as Z
from math import lcm
import json, hashlib
R=Path(__file__).resolve().parent;P=R.parent/'sdirk-eight-ten-stage-depth-seven-finite-real-diagonals'
m=SourceFileLoader('first_clock_word',str(P/'word_matrix.py')).load_module()
data=json.loads((P/'candidates.json').read_text())
D={k:Z(v) for k,v in data['factors'].items()}
def dg(z):return hashlib.sha256((','.join(map(str,z))+';').encode()).hexdigest()
def polyJ():
 X=m.X; q=m.targets([(1,0)]);B=[-2*X**2,4*X,-m.one]
 H=[3*X,-m.one];t=[-X,m.one]
 V=m.tmul([-5*X,3*m.one],[q[0],q[1]])+[m.zero]
 return [X**2*v+(k-4*(t[i] if i<2 else m.zero)*X**2)*m.L for i,(v,k) in enumerate(zip(V,m.tmul(B,H)))]
def run():
 J=polyJ();group={}
 for S in combinations(range(1,7),4):
  if S[:2]!=(1,2):continue
  key=''.join(map(str,S));f,_,old=m.projection(S)
  cross=m.R3(f,J);assert cross.degree()==111 and old.degree()==204
  red,r=divmod(cross,D['g']**18*D['L']**3);assert not r
  unit=red.content()*(1 if red.leading_coefficient()>0 else -1);red=red//unit
  assert red.degree()==72 and unit*red*D['g']**18*D['L']**3==cross
  names=tuple(sorted(set(data['rawResultantFactorization'][key])-{'g','L','d42'}))
  assert (S[2]==3)==('d42' in data['rawResultantFactorization'][key])
  if names in group:assert group[names]==red
  else:group[names]=red
  print(key,'unit',unit,'actual determinant degree',cross.degree(),'normalized degree',red.degree(),dg(red))
 assert len(group)==3
 for keys,x in group.items():
  exc=Z([1])
  for k in keys:exc*=D[k]
  one,u,v=Q(x).xgcd(Q(exc));assert one==1
  den=lcm(int(u.denom()),int(v.denom()));a=(u*den).numer();b=(v*den).numer()
  assert a*x+b*exc==den and den>0
  print('excluded',' '.join(keys),'degree',exc.degree(),'exact positive Bezout constant bits',den.bit_length())
 print('all six layouts reconstructed over the integers')
if __name__=='__main__':run()
