from anchor import *
from receipt import emit,crt,vec
from hashlib import sha256
import json
ROOT=Path(__file__).resolve().parent
NAME='SDIRK8UndetectedLastFiveQuadraticFourth'
head='A genuine nonzero quadratic envelope and unique subsequent silent clock above each ordinary configuration.'
def main():
 rec={}
 for p,vs in PPL:
  for v,fr,re in itertools.product(vs,('star','arithmetic'),('star','arithmetic')):
   roots=sorted((int(t),int(e)) for t,e in monic4fr(p,v,fr).roots());assert len(roots)==3 and all(e==1 for t,e in roots)
   for t,e in roots:
    F,rr=fixed(fr,re,p,v,t);key=fr+re.capitalize()+'Root'+str(t)+'V'+str(v)+'At'+str(p);rec[key]=(p,vec(F,crt(F,rr)))
 assert len(rec)==48;emit(ROOT/'receipts.json',json.dumps(rec,sort_keys=True,separators=(',',':'))+'\n')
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
  decide (2 ≤ p ∧ 144*(p-1)^2 < base) &&
  bounded 72 p f && bounded 72 p h && bounded 72 p u && bounded 72 p v &&
  bounded 144 ((base-2)/p+1) a && (f*u+h*v == 1+p*a)
'''
 for k,(p,ls) in sorted(rec.items()):
  for tag,arr in zip('fhuva',ls):
   assert len(arr)<=(144 if tag=='a' else 72) and all(0<=a<2**40 for a in arr);n=sum(a<<(40*i) for i,a in enumerate(arr));assert [((n>>(40*i))%2**40) for i in range(len(arr))]==arr;t+='def '+k+tag+' : Nat := '+hex(n)+'\n'
  t+='theorem '+k+' : gate '+str(p)+' '+' '.join(k+s for s in 'fhuva')+' = true := by decide\n';print('nonvertical physical fourth quadratic receipt',k,sha256(repr(ls).encode()).hexdigest(),flush=True)
 t+='end RKCert.Portable.'+NAME+'\nend\n';emit(ROOT.parents[1]/'lean/RKCert/ReviewedNative'/(NAME+'.lean'),t)

if __name__=='__main__':main()
