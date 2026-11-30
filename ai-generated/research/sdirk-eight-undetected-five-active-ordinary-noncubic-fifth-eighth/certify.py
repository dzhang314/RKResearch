from sections import *
from receipt import emit,crt,vec
from hashlib import sha256
import json
ROOT=Path(__file__).resolve().parent
NAME='SDIRK8UndetectedOrdinaryNoncubicFifthEighth'
head='Free noncubic ordinary fifth in the five-clock active-eighth undetected sector.'
def main():
 rec={}
 for p,vs in PLACES:
  for v,fr,re in itertools.product(vs,('star','arithmetic'),('star','arithmetic')):
   F,rows,outer=finite(fr,re,p,v);key=fr+re.capitalize()+'V'+str(v)+'At'+str(p);rec[key+'Lifts']=(p,vec(F,crt(F,rows)))
   if outer is not None:rec[key+'Outer']=(p,vec(*outer))
 assert len(rec)==24;emit(ROOT/'receipts.json',json.dumps(rec,sort_keys=True,separators=(',',':'))+'\n')
 t='''module

public import Init

/-! '''+head+''' -/
@[expose] public section
namespace RKCert.Portable.'''+NAME+'''
set_option maxRecDepth 10000
set_option maxHeartbeats 0
def base : Nat := 1099511627776
def bounded : Nat → Nat → Nat → Bool
  | 0, _, n => n == 0
  | k+1, l, n => if n == 0 then true else decide (n % base < l) && bounded k l (n >>> 40)
def gate (p f h u v a : Nat) : Bool :=
  decide (2 ≤ p ∧ 900*(p-1)^2 < base) &&
  bounded 450 p f && bounded 450 p h && bounded 450 p u && bounded 450 p v &&
  bounded 900 ((base-2)/p+1) a && (f*u+h*v == 1+p*a)
'''
 for k,(p,ls) in sorted(rec.items()):
  for tag,arr in zip('fhuva',ls):
   assert len(arr)<=(900 if tag=='a' else 450) and all(0<=a<2**40 for a in arr);n=sum(a<<(40*i) for i,a in enumerate(arr));assert [((n>>(40*i))%2**40) for i in range(len(arr))]==arr;t+='def '+k+tag+' : Nat := '+hex(n)+'\n'
  t+='theorem '+k+' : gate '+str(p)+' '+' '.join(k+s for s in 'fhuva')+' = true := by decide\n';print('free-fifth bounded arithmetic receipt',k,sha256(repr(ls).encode()).hexdigest(),flush=True)
 t+='end RKCert.Portable.'+NAME+'\nend\n';emit(ROOT.parents[1]/'lean/RKCert/ReviewedNative'/(NAME+'.lean'),t)

if __name__=='__main__':main()
