from fibers import *
import sys, sympy
from pathlib import Path
import json,hashlib
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent/'sdirk-eight-undetected-five-active-ordinary-fourth-sixth-eighth'))
from receipt import vec,emit,crt
NAME='SDIRK8NineActiveConstantMixedLiteralGauss'
def main():
 rec={}
 for p,vs in ((30119,(4375,25744)),(30137,(8208,21929))):
  for v in vs:
   assert sympy.isprime(p) and 2*v*v%p==1
   for fr,re,sl,ig in product((True,False),(True,False),range(2),range(4)):
    ft,rs=ctl(p,v,fr,re,sl,ig);rec[('s' if fr else 'a')+('s' if re else 'a')+'s'+str(sl)+'g'+str(ig)+'v'+str(v)+'At'+str(p)]=(p,vec(ft,crt(ft,sorted(rs,key=lambda x:(x[0].degree(),list(map(int,x[0].coeffs())))))))
 assert len(rec)==128;emit(ROOT/'receipts.json',json.dumps(rec,sort_keys=True,separators=(',',':'))+'\n');t='''module

public import Init

/-! Nine active distinct clocks, constant reverse numerator and genuine mixed Gauss literal. -/
@[expose] public section
namespace RKCert.Portable.SDIRK8NineActiveConstantMixedLiteralGauss
def base : Nat := 1099511627776
def bounded : Nat → Nat → Nat → Bool
  | 0, _, n => n == 0
  | k+1, l, n => n == 0 || (decide (n % base < l) && bounded k l (n >>> 40))
def gate (p f h u v a : Nat) : Bool :=
  decide (2 ≤ p ∧ 120*(p-1)^2 < base) && bounded 60 p f && bounded 60 p h &&
  bounded 60 p u && bounded 60 p v && bounded 120 ((base-2)/p+1) a && (f*u+h*v == 1+p*a)
'''
 for nm,(p,z) in sorted(rec.items()):
  digits=[]
  for key,row in zip('fhuva',z):
   assert len(row)<=(120 if key=='a' else 60) and all(0<=r<2**40 for r in row);n=sum(a<<(40*i) for i,a in enumerate(row));assert [(n>>(40*i))%2**40 for i in range(len(row))]==row;digits.append(hex(n))
  t+='theorem '+nm+' : gate '+str(p)+' '+' '.join(digits)+' = true := by decide\n';print('nine-live Gauss literal dual-gap and actual fifth receipt',nm,hashlib.sha256(repr(z).encode()).hexdigest(),flush=True)
 t+='end RKCert.Portable.'+NAME+'\nend\n';emit(ROOT.parents[1]/'lean/RKCert/ReviewedNative'/(NAME+'.lean'),t)
if __name__=='__main__':main()
