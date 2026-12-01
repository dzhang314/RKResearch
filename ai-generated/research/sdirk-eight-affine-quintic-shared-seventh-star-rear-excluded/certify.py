from fibers import nmod_poly,go
import sys
from pathlib import Path
import json,hashlib
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent/'sdirk-eight-undetected-five-active-ordinary-fourth-sixth-eighth'))
from receipt import vec,emit,crt
NAME='SDIRK8AffineQuinticSharedSeventhStarRear'
def main():
 rec={}
 for p in (20353,28921):
  vs=nmod_poly([-1,0,2],p).roots();us=nmod_poly([-6,18,-9,1],p).roots();assert len(vs)==2 and len(us)==3 and all(e==1 for a,e in us+vs)
  for v0,e in vs:
   for u0,d in us:
    for st in (True,False):
     v,u=int(v0),int(u0);F,items=go(p,u,v,st,True);F=F/F.leading_coefficient();rec[('star' if st else 'arith')+'U'+str(u)+'V'+str(v)+'At'+str(p)]=(p,vec(F,crt(F,sorted(items,key=lambda x:(x[0].degree(),list(map(int,x[0].coeffs())))))))
 assert len(rec)==24;emit(ROOT/'receipts.json',json.dumps(rec,sort_keys=True,separators=(',',':'))+'\n');t='''module

public import Init

/-! Fixed true seventh mark on the star rear; both literal fronts. -/
@[expose] public section
namespace RKCert.Portable.SDIRK8AffineQuinticSharedSeventhStarRear
set_option maxRecDepth 10000
set_option maxHeartbeats 0
def base : Nat := 1099511627776
def bounded : Nat → Nat → Nat → Bool
  | 0, _, n => n == 0
  | k+1, l, n => n == 0 || (decide (n % base < l) && bounded k l (n >>> 40))
def gate (p f h u v a : Nat) : Bool :=
  decide (2 ≤ p ∧ 80*(p-1)^2 < base) && bounded 40 p f && bounded 40 p h &&
  bounded 40 p u && bounded 40 p v && bounded 80 ((base-2)/p+1) a && (f*u+h*v == 1+p*a)
'''
 for nm,(p,z) in sorted(rec.items()):
  digits=[]
  for key,row in zip('fhuva',z):
   assert len(row)<=(80 if key=='a' else 40) and all(0<=r<2**40 for r in row);n=sum(a<<(40*i) for i,a in enumerate(row));assert [(n>>(40*i))%2**40 for i in range(len(row))]==row;digits.append(hex(n))
  t+='theorem '+nm+' : gate '+str(p)+' '+' '.join(digits)+' = true := by decide\n';print('verified true marked seventh star-rear norm receipt',nm,hashlib.sha256(repr(z).encode()).hexdigest(),flush=True)
 t+='end RKCert.Portable.'+NAME+'\nend\n';emit(ROOT.parents[1]/'lean/RKCert/ReviewedNative'/(NAME+'.lean'),t)
if __name__=='__main__':main()
