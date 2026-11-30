from zero import *
from pathlib import Path
import json,hashlib
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent/'sdirk-eight-undetected-five-active-ordinary-fourth-sixth-eighth'))
from receipt import vec,emit,crt
NAME='SDIRK8OneFrontCoprimeArithmeticHeadZeroFifth'
def main():
 rec={}
 for p,vs in [(20297,(1992,18305)),(20887,(8241,12646))]:
  for v in vs:
   assert 2*v*v%p==1;f,rows=run(p,v)
   for (slot,re),rs in rows.items():rec['v'+str(v)+'At'+str(p)+'Slot'+str(slot)+re]=(p,vec(f,crt(f,rs)))
 assert len(rec)==16;emit(ROOT/'receipts.json',json.dumps(rec,sort_keys=True,separators=(',',':'))+'\n');t='''module

public import Init

/-! Zero forward cubic defect at the genuine fifth in both arithmetic opening placements, both rears. -/
@[expose] public section
namespace RKCert.Portable.SDIRK8OneFrontCoprimeArithmeticHeadZeroFifth
def base : Nat := 1099511627776
def bounded : Nat → Nat → Nat → Bool
  | 0, _, n => n == 0
  | k+1, l, n => n == 0 || (decide (n % base < l) && bounded k l (n >>> 40))
def gate (p f h u v a : Nat) : Bool :=
  decide (2 ≤ p ∧ 12*(p-1)^2 < base) && bounded 6 p f && bounded 6 p h &&
  bounded 6 p u && bounded 6 p v && bounded 12 ((base-2)/p+1) a && (f*u+h*v == 1+p*a)
'''
 for nm,(p,z) in sorted(rec.items()):
  digits=[]
  for key,row in zip('fhuva',z):
   assert len(row)<=(12 if key=='a' else 6) and all(0<=r<2**40 for r in row);n=sum(a<<(40*i) for i,a in enumerate(row));assert [(n>>(40*i))%2**40 for i in range(len(row))]==row;digits.append(hex(n))
  t+='theorem '+nm+' : gate '+str(p)+' '+' '.join(digits)+' = true := by decide\n';print('small actual-fifth cover and double rear receipt',nm,hashlib.sha256(repr(z).encode()).hexdigest(),flush=True)
 t+='end RKCert.Portable.'+NAME+'\nend\n';emit(ROOT.parents[1]/'lean/RKCert/ReviewedNative'/(NAME+'.lean'),t)
if __name__=='__main__':main()
