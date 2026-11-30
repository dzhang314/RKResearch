"""Source-bound finite Bézout receipts; compact canonically packed finite arrays."""
from pathlib import Path
import json,os
here=Path(__file__).parent;TR={}
def keep(p,tag,f,h,save=False):
 from flint import nmod_poly
 h=h%f;one,u,v=f.xgcd(h);assert one==1 and f*u+h*v==1
 rows=[list(map(int,z.coeffs())) for z in (f,h,u,v)];n=f.degree();assert all(len(ls)<=n+1 for ls in rows);L=max(len(rows[0])+len(rows[2]),len(rows[1])+len(rows[3]))-1;arr=[0]*L
 for a,b in ((rows[0],rows[2]),(rows[1],rows[3])):
  for i,e in enumerate(a):
   if e:
    for j,y in enumerate(b):arr[i+j]+=e*y
 arr[0]-=1;assert all(z>=0 and z%p==0 for z in arr);rows.append([z//p for z in arr]);TR[p,tag]=rows
NAME='SDIRK8GenuineMixedQuinticArithmeticFreeHead'
PRE='''module

public import Init

/-! Two clock sections and ten source-bound genuine fifth- and sixth-stage cuts. -/
@[expose] public section
namespace RKCert.Portable.SDIRK8GenuineMixedQuinticArithmeticFreeHead
set_option maxHeartbeats 20000000
set_option maxRecDepth 50000
def block : Nat := 1 <<< 40
def bounded (n x bound : Nat) : Bool :=
  let quarter := 1 <<< (10*n)
  let sq := quarter*quarter
  let top := sq*sq
  let ones := (top-1)/(block-1)
  let hi := (block/2)*ones
  decide (x < top ∧ 0 < bound ∧ bound < block/2) &&
    (x &&& hi) == 0 && ((x+(block/2-bound)*ones) &&& hi) == 0
def gate (p n F H U V A : Nat) : Bool :=
  let m := 2*n*p+1
  decide (1 < p ∧ 1 < n ∧ 1+p*m < block) &&
    bounded n F p && bounded n H p && bounded n U p && bounded n V p &&
    bounded (2*n) A m && F*U+H*V == 1+p*A
'''
def finish(direct=False,emit=False):
 from hashlib import sha256
 from pathlib import Path
 pack=lambda row:sum(z<<(40*i) for i,z in enumerate(row));info={};src=PRE
 for (pr,n),rows in sorted(TR.items()):
  if pr!=1783 and direct:continue
  h=sha256(';'.join(','.join(map(str,row)) for row in rows).encode()).hexdigest();info[f'{pr}_{n}']=h
  if pr!=1783:continue
  N=len(rows[0]);B=1<<40;m=2*N*pr+1
  def check(z,ell,cap):
   a=pack(z);top=1<<(40*ell);mask=top//(B-1)*(B//2);ones=(top-1)//(B-1);assert mask==ones*(B//2);return a<top and not (a&mask) and not ((a+(B//2-cap)*ones)&mask)
  assert 1+pr*m<B and check(rows[4],2*N,m) and all(check(row,N,pr) for row in rows[:4]);assert all(all(0<=v<(m if j==4 else pr) for v in row) for j,row in enumerate(rows));assert pack(rows[0])*pack(rows[2])+pack(rows[1])*pack(rows[3])==1+pr*pack(rows[4]);
  for l,row in zip('FHUVQ',rows):src+='def '+n+l+' : Nat := '+hex(pack(row))+'\n'
  src+='theorem '+n+'Checked : gate '+str(pr)+' '+str(N)+' '+' '.join(n+l for l in 'FHUVQ')+' = true := by decide\n'
 src+='end RKCert.Portable.'+NAME+'\nend\n';p=here.parents[1]/'lean/RKCert/ReviewedNative'/(NAME+'.lean');ip=here/'receipts.json'
 if emit:p.write_text(src);ip.write_text(json.dumps(info,sort_keys=True,separators=(',',':'))+'\n')
 else:
  srcinfo=json.loads(ip.read_text());assert info==({s:v for s,v in srcinfo.items() if s.startswith('1783_')} if direct else srcinfo);assert p.read_text()==src
 assert len(info)==(12 if direct else 24);print('source-bound reduced pairs and importing Lean gates',len(info),12,flush=True)
