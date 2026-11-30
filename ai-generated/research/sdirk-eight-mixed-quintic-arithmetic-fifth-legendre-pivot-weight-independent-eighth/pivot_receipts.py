"""Finite source-bound Bezout identities, checked without carries on all 32 polynomial gates and six cardinal matrix gates."""
from pathlib import Path
import json
from hashlib import sha256
from flint import fmpz_poly as Z
here=Path(__file__).resolve().parent
TR={};MATR={}
NAME='SDIRK8GenuineMixedQuinticArithmeticFifthLegendrePivot'
def keep(n,p,f,h):
 h=h%f;o,u,v=f.xgcd(h);assert o==1 and f*u+h*v==1
 a=[list(map(int,z.coeffs())) for z in (f,h,u,v)];s=Z(a[0])*Z(a[2])+Z(a[1])*Z(a[3])-1
 assert all(int(x)>=0 and int(x)%p==0 for x in s.coeffs());a.append([int(x)//p for x in s.coeffs()]);TR[n]=(p,a)
def matkeep(n,p,W,c,R):
 from itertools import combinations
 from flint import nmod_mat as Mat
 rc=next((i,j,k,l) for i,j in combinations(range(5),2) for k,l in combinations(range(3),2) if (W[i][k]*W[j][l]-W[i][l]*W[j][k])%p)
 d=int(Mat(R,p).det());assert d and c[1]==1 and all(sum(a*b for a,b in zip(c,r))%p==0 for r in W);MATR[n]=(p,W,c,R,rc,d)
def matpre():
 from itertools import permutations
 term=lambda k:'*'.join('ev a '+str(i)+' '+str(j) for i,j in enumerate(k))
 args=list(permutations(range(4)));exp=''.join((' - ' if sum(x>y for i,x in enumerate(k) for y in k[i+1:])%2 else ' + ')+term(k) for k in args)
 return ('def ev (a : List (List Int)) (i j : Nat) : Int := a[i]![j]!\n'
 'def d4 (a : List (List Int)) : Int := 0'+exp+'\n'
 'def matgate (p : Int) (w : List (List Int)) (c : List Int) (r : List (List Int)) (i j k l : Nat) (d : Int) : Bool :=\n'
 '  decide (1 < p ∧ c[1]! % p = 1 ∧ d4 r % p = d ∧ 0 < d ∧ d < p ∧\n'
 '    (ev w i k * ev w j l - ev w i l * ev w j k) % p ≠ 0) &&\n'
 '    w.all (fun a => decide ((a[0]! * c[0]! + a[1]! * c[1]! + a[2]! * c[2]!) % p = 0))\n')
def finish(direct=False,emit=False):
 from receipt import PRE as old
 src=old.replace('Two clock sections and ten source-bound genuine fifth- and sixth-stage cuts.','Finite source-bound scalar and four-head ordinary cardinal obstructions for the true fifth Legendre pivot.').replace('SDIRK8GenuineMixedQuinticArithmeticFreeHead',NAME)
 info={};pack=lambda row:sum(z<<(40*i) for i,z in enumerate(row));written=set()
 for n,(p,a) in sorted(TR.items()):
  info[n]=sha256(repr(a).encode()).hexdigest();N=len(a[0]);B=1<<40;m=2*N*p+1
  assert 1+p*m<B and all(len(r)<=N for r in a[:4]) and len(a[-1])<=2*N
  assert all(all(0<=z<(m if j==4 else p) for z in r) for j,r in enumerate(a));assert pack(a[0])*pack(a[2])+pack(a[1])*pack(a[3])==1+p*pack(a[4])
  if direct:continue
  for l,row in zip('FHUVQ',a):src+='def '+n+l+' : Nat := '+hex(pack(row))+'\n'
  src+='theorem '+n+'Checked : gate '+str(p)+' '+str(N)+' '+' '.join(n+l for l in 'FHUVQ')+' = true := by decide\n';written.add(n)
 src+=matpre()
 for n,(p,w,c,r,rc,d) in sorted(MATR.items()):
  info[n]=sha256(repr((w,c,r,rc,d)).encode()).hexdigest()
  if direct:continue
  for key,a in (('W',w),('C',c),('R',r)):src+='def '+n+key+' : '+('List Int' if key=='C' else 'List (List Int)')+' := '+str(a)+'\n'
  src+='theorem '+n+'Checked : matgate '+str(p)+' '+' '.join(n+k for k in 'WCR')+' '+' '.join(map(str,rc))+' '+str(d)+' = true := by decide\n'
 src+='end RKCert.Portable.'+NAME+'\nend\n';p0=here.parents[1]/'lean/RKCert/ReviewedNative'/(NAME+'.lean');ip=here/'receipts.json'
 if emit:
  assert not direct;p0.write_text(src);ip.write_text(json.dumps(info,sort_keys=True,separators=(',',':'))+'\n')
 else:
  expected=json.loads(ip.read_text());assert info==({k:v for k,v in expected.items() if not k.startswith('p1129')} if direct else expected)
  if not direct:assert p0.read_text()==src
 assert len(info)==(34 if direct else 38);print('bound finite polynomial and cardinal-matrix receipts',len(info),flush=True)
