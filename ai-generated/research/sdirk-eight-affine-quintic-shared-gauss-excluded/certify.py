from fibers import *
import sys
from pathlib import Path
import json,hashlib
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent/'sdirk-eight-undetected-five-active-ordinary-fourth-sixth-eighth'))
from receipt import vec,emit,crt
NAME='SDIRK8AffineQuinticSharedGauss'
def main():
 rec={}
 for p,vs in ((30119,(4375,25744)),(30137,(8208,21929))):
  for v in vs:
   assert 2*v*v%p==1
   for zz,_ in nmod_poly([1,-20,90,-140,70],p).roots():
    b=int(zz)
    for fr,re in product((True,False),repeat=2):
     ft,rows,_=ck(p,v,b,fr,re);ft=ft/ft.leading_coefficient();rec[('s' if fr else 'a')+('s' if re else 'a')+'G'+str(b)+'V'+str(v)+'At'+str(p)]=(p,vec(ft,crt(ft,sorted(rows,key=lambda x:(x[0].degree(),list(map(int,x[0].coeffs())))))))
 assert len(rec)==64;emit(ROOT/'receipts.json',json.dumps(rec,sort_keys=True,separators=(',',':'))+'\n');t='''module

public import Init

/-! All shared Gaussian holes of the affine-reverse quintic, excluding an actual silent eighth separately. -/
@[expose] public section
namespace RKCert.Portable.SDIRK8AffineQuinticSharedGauss
def base : Nat := 1099511627776
def bounded : Nat → Nat → Nat → Bool
  | 0, _, n => n == 0
  | k+1, l, n => n == 0 || (decide (n % base < l) && bounded k l (n >>> 40))
def gate (p f h u v a : Nat) : Bool :=
  decide (2 ≤ p ∧ 40*(p-1)^2 < base) && bounded 20 p f && bounded 20 p h &&
  bounded 20 p u && bounded 20 p v && bounded 40 ((base-2)/p+1) a && (f*u+h*v == 1+p*a)
'''
 for nm,(p,z) in sorted(rec.items()):
  digits=[]
  for key,row in zip('fhuva',z):
   assert len(row)<=(40 if key=='a' else 20) and all(0<=r<2**40 for r in row);n=sum(a<<(40*i) for i,a in enumerate(row));assert [(n>>(40*i))%2**40 for i in range(len(row))]==row;digits.append(hex(n))
  t+='theorem '+nm+' : gate '+str(p)+' '+' '.join(digits)+' = true := by decide\n';print('complete shared Gaussian fourth/fifth/middle pair norm receipt',nm,hashlib.sha256(repr(z).encode()).hexdigest(),flush=True)
 t+='end RKCert.Portable.'+NAME+'\nend\n';emit(ROOT.parents[1]/'lean/RKCert/ReviewedNative'/(NAME+'.lean'),t)
if __name__=='__main__':main()
