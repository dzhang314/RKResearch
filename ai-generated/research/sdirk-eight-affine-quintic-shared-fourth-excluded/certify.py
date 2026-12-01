from fibers import *
import sys
from pathlib import Path
import json,hashlib
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent/'sdirk-eight-undetected-five-active-ordinary-fourth-sixth-eighth'))
from receipt import vec,emit,crt
NAME='SDIRK8AffineQuinticSharedFourth'
def main():
 rec={}
 # The same split v-place certifies irreducibility of both actual H4 cubics over Q(v).
 for front in (True,False):
  assert par(23,14,front)[-1].degree()==3 and not par(23,14,front)[-1].roots()
 for p,vs in ((20353,(2922,17431)),(28921,(6095,22826))):
  for v in vs:
   for front,rear in product((True,False),repeat=2):
    roots=par(p,v,front)[-1].roots();assert len(roots)==3 and all(m==1 for _,m in roots)
    for s0,_ in roots:
     s=int(s0);ft,rows=ck(p,v,front,s,rear);ft=ft/ft.leading_coefficient();rec[('s' if front else 'a')+('s' if rear else 'a')+'S'+str(s)+'V'+str(v)+'At'+str(p)]=(p,vec(ft,crt(ft,sorted(rows,key=lambda x:(x[0].degree(),list(map(int,x[0].coeffs())))))))
 assert len(rec)==48;emit(ROOT/'receipts.json',json.dumps(rec,sort_keys=True,separators=(',',':'))+'\n');t='''module

public import Init

/-! All finite rear sections of the actual fourth shared root of an affine reverse numerator. -/
@[expose] public section
namespace RKCert.Portable.SDIRK8AffineQuinticSharedFourth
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
  t+='theorem '+nm+' : gate '+str(p)+' '+' '.join(digits)+' = true := by decide\n';print('true marked fourth finite rear and fifth ghost-free norm receipt',nm,hashlib.sha256(repr(z).encode()).hexdigest(),flush=True)
 t+='end RKCert.Portable.'+NAME+'\nend\n';emit(ROOT.parents[1]/'lean/RKCert/ReviewedNative'/(NAME+'.lean'),t)
if __name__=='__main__':main()
