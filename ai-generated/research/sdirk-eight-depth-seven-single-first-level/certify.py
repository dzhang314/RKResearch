"""Original integral projection and genuine degree-42 three-cubic gcd."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
from itertools import combinations
from flint import fmpz_poly as Z, fmpq_poly as Q
import json,hashlib
R=Path(__file__).resolve().parent;P=R.parent/'sdirk-eight-ten-stage-depth-seven-finite-real-diagonals'
m=SourceFileLoader('w',str(P/'word_matrix.py')).load_module()
data=json.loads((P/'candidates.json').read_text());D={k:Z(v) for k,v in data['factors'].items()}
def qgcd(a,b,p):
 def clean(v):
  v=[Q(x)%p for x in v]
  while v and v[-1].is_zero():v.pop()
  return v
 def norm(v):
  d,u,_=v[-1].xgcd(p);assert d==1 and (u*v[-1])%p==1
  return [x*u%p for x in v]
 a,b=clean(a),clean(b)
 while b:
  b=norm(b)
  while len(a)>=len(b):
   k=len(a)-len(b);z=a[-1];a=clean([x if j<k else x-z*b[j-k] for j,x in enumerate(a)])
  a,b=b,a
 return norm(a) if a else []
def rowcubic():
 G=m.X;one=m.one;T=[-G,one];B=[-2*G**2,4*G,-one];H=[3*G,-one]
 q=m.targets([(1,0)]);W=[q[0],q[1]]
 V=m.tmul([3*T[0]-2*G,3*one],W)+[m.zero];E=m.tmul(B,H)
 return [G**2*v+(e-4*(T[i] if i<2 else m.zero)*G**2)*m.L for i,(v,e) in enumerate(zip(V,E))]
if __name__=='__main__':
 J=rowcubic();K=Q(D['d42']);assert D['d42'].factor()[1]==[(D['d42'],1)]
 for S in combinations(range(1,7),4):
  if S[:2]!=(1,2):continue
  key=''.join(map(str,S));f,h,z=m.projection(S);u,v=m.R3(f,J),m.R3(h,J);d=z.gcd(u).gcd(v)
  assert (z.degree(),u.degree(),v.degree())==(204,111,140)
  want={'g','L'}|({'d42'} if S[2]==3 else set());factors={k:exp for p,exp in d.factor()[1] for k,z0 in D.items() if z0==p}
  assert set(factors)==want and sum(D[k].degree()*v for k,v in factors.items())==d.degree()
  print(key,'original degrees 204 111 140; intersection',sorted(factors.items()))
  if 'd42' in want:
   U=qgcd(qgcd(f,h,K),J,K);assert len(U)==2 and U[1]==1;x=-U[0]
   for a in [f,h,J]:
    e=Q([])
    for z0 in reversed(a):e=(e*x+Q(z0))%K
    assert e.is_zero()
   assert not ((x-Q(m.X))%K).is_zero()
   h=hashlib.sha256((';'.join(map(str,x))+';').encode()).hexdigest()
   print('unique actual common first-clock candidate in original degree-42 field',h)
 print('single first interior level requires singleton 2 and 3, and one of 16 positive degree-42 diagonals; not existence')
