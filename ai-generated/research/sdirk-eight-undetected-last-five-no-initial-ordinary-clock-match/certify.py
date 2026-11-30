from families import *
from receipt import emit,crt,vec
from hashlib import sha256
import json
ROOT=Path(__file__).resolve().parent
NAME='SDIRK8UndetectedLastFiveInitialPegsAbsent'
head='Neither early silent clock occurs among the five distinct ordinary occupied sites.'
def main():
 rec={}
 for p,vs in PPL:
  for v,fr,re,which,at in itertools.product(vs,('star','arithmetic'),('star','arithmetic'),(2,3),range(6,11)):
   F,rows=run(fr,re,p,v,which,at);key=fr+re.capitalize()+'Head'+str(which)+'At'+str(at)+'V'+str(v)+'P'+str(p);rec[key]=(p,vec(F,crt(F,rows)))
 assert len(rec)==160;emit(ROOT/'receipts.json',json.dumps(rec,sort_keys=True,separators=(',',':'))+'\n')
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
  decide (2 ≤ p ∧ 80*(p-1)^2 < base) &&
  bounded 40 p f && bounded 40 p h && bounded 40 p u && bounded 40 p v &&
  bounded 80 ((base-2)/p+1) a && (f*u+h*v == 1+p*a)
'''
 for k,(p,ls) in sorted(rec.items()):
  for tag,arr in zip('fhuva',ls):
   assert len(arr)<=(80 if tag=='a' else 40) and all(0<=a<2**40 for a in arr);n=sum(a<<(40*i) for i,a in enumerate(arr));assert [((n>>(40*i))%2**40) for i in range(len(arr))]==arr;t+='def '+k+tag+' : Nat := '+hex(n)+'\n'
  t+='theorem '+k+' : gate '+str(p)+' '+' '.join(k+s for s in 'fhuva')+' = true := by decide\n';print('individual terminal cardinal full-support receipt',k,sha256(repr(ls).encode()).hexdigest(),flush=True)
 t+='end RKCert.Portable.'+NAME+'\nend\n';emit(ROOT.parents[1]/'lean/RKCert/ReviewedNative'/(NAME+'.lean'),t)

if __name__=='__main__':main()
