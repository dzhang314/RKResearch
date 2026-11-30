"""Finite source-bound Bezout identities, checked without carries on 21 corrected affine-star gates."""
from pathlib import Path
import json
from hashlib import sha256
from flint import fmpz_poly as Z
here=Path(__file__).resolve().parent
TR={}
NAME='SDIRK8AffineQuinticNoncubicStarWeightIndependent'
def keep(n,p,f,h):
 h=h%f;o,u,v=f.xgcd(h);assert o==1 and f*u+h*v==1
 a=[list(map(int,z.coeffs())) for z in (f,h,u,v)];s=Z(a[0])*Z(a[2])+Z(a[1])*Z(a[3])-1
 assert all(int(x)>=0 and int(x)%p==0 for x in s.coeffs());a.append([int(x)//p for x in s.coeffs()]);TR[n]=(p,a)
def finish(direct=False,emit=False):
 import sys;sys.path.insert(0,str(here.parent/'sdirk-eight-mixed-quintic-regular-arithmetic-free-head-weight-independent-eighth'))
 from receipt import PRE as old
 src=old.replace('Two clock sections and ten source-bound genuine fifth- and sixth-stage cuts.','Two original degree-599 height splits and 19 true affine pole or fourth boundary fibers.').replace('SDIRK8GenuineMixedQuinticArithmeticFreeHead',NAME)
 src=src.replace('1 <<< 40','1 <<< 56').replace('10*n','14*n');info={};pack=lambda row:sum(z<<(56*i) for i,z in enumerate(row));written=set()
 for n,(p,a) in sorted(TR.items()):
  info[n]=sha256(repr(a).encode()).hexdigest();N=len(a[0]);B=1<<56;m=2*N*p+1
  assert 1+p*m<B and all(len(r)<=N for r in a[:4]) and len(a[-1])<=2*N
  assert all(all(0<=z<(m if j==4 else p) for z in r) for j,r in enumerate(a));assert pack(a[0])*pack(a[2])+pack(a[1])*pack(a[3])==1+p*pack(a[4])
  if direct:continue
  for l,row in zip('FHUVQ',a):src+='def '+n+l+' : Nat := '+hex(pack(row))+'\n'
  src+='theorem '+n+'Checked : gate '+str(p)+' '+str(N)+' '+' '.join(n+l for l in 'FHUVQ')+' = true := by decide\n';written.add(n)
 src+='end RKCert.Portable.'+NAME+'\nend\n';p0=here.parents[1]/'lean/RKCert/ReviewedNative'/(NAME+'.lean');ip=here/'receipts.json'
 if emit:
  assert not direct;p0.write_text(src);ip.write_text(json.dumps(info,sort_keys=True,separators=(',',':'))+'\n')
 else:
  expected=json.loads(ip.read_text());assert info==({k:v for k,v in expected.items() if not k.startswith('p1129global')} if direct else expected)
  if not direct:assert p0.read_text()==src
 assert len(info)==21;print('bound finite Bezout receipts',len(info),flush=True)
