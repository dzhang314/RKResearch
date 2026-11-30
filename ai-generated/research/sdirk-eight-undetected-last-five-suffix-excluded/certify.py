from height import *
from places import *
from receipt import emit,vec
from hashlib import sha256
import json
ROOT=Path(__file__).resolve().parent
NAME='SDIRK8UndetectedLastFiveSuffixExcluded'
def liftbase(src,p,delta,C):
 out={}
 for (iv,t,w),q in src.items():
  e=(t,w,0,0);out[e]=(out.get(e,0)+q*(delta if iv else 1))%p
 return C.from_dict(out)
def main():
 primes={};receipts={}
 for fr,re in itertools.product(('star','arithmetic'),repeat=2):
  law=fr+re.capitalize();hc,hd,fc,fd,grade,pr,wide=height(fr,re);PP=[(p,a,s) for p,a,s,obs in pr];assert len({p for p,a,s in PP})==len(PP);primes[law]=(wide,PP)
  for p,vs in PPL:
   for v in vs:
    assert (hd*fd)%p!=0
    h,out=raw_hom(fr,re,p,v,3);C=h.context();assert liftbase(hc,p,2*v,C)==hd*h and liftbase(fc,p,2*v,C)==fd*out[0][1]
    general,exception=payment(fr,re,p,v,3,h,out);key=law+'V'+str(v)+'At'+str(p);receipts[key+'Full']=(p,vec(*general))
    if exception is not None:receipts[key+'Boundary']=(p,vec(*exception))
 assert len(receipts)==24;emit(ROOT/'receipts.json',json.dumps(receipts,sort_keys=True,separators=(',',':'))+'\n');emit(ROOT/'height-primes.json',json.dumps(primes,sort_keys=True,separators=(',',':'))+'\n')
 stock_source(primes,receipts)
def stock_source(primes,receipts):
 t='''module

public import Init

/-! The undetected five-active-stage suffix at the strict order-eight width-ten floor is impossible. -/
@[expose] public section
namespace RKCert.Portable.SDIRK8UndetectedLastFiveSuffixExcluded
set_option maxRecDepth 10000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def base : Nat := 17592186044416
def bounded : Nat → Nat → Nat → Bool
  | 0, _, n => n == 0
  | k+1, l, n => if n == 0 then true else decide (n % base < l) && bounded k l (n >>> 44)
def gate (p f h u v a : Nat) : Bool :=
  decide (2 ≤ p ∧ 1800*(p-1)^2 < base) &&
  bounded 900 p f && bounded 900 p h && bounded 900 p u && bounded 900 p v &&
  bounded 1800 ((base-2)/p+1) a && (f*u+h*v == 1+p*a)

def powLoop (p : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, z => z
  | k+1, a, e, z => powLoop p k (a*a % p) (e/2) (if e%2 == 1 then z*a%p else z)
def proth (r : Nat × Nat × Nat) : Bool :=
  let p := r.1
  let a := r.2.1
  let d := r.2.2
  let k := (p-1)/2^40
  decide (1 < p ∧ p = k*2^40+1 ∧ k%2 = 1 ∧ k < 2^40) &&
    (powLoop p 64 a ((p-1)/2) 1 == p-1) && (d*d%p == 2)
def block (rows : List (Nat × Nat × Nat)) (total : Nat) : Bool :=
  rows.all proth && (rows.foldl (fun a r => a*r.1) 1 == total)
'''
 rows=max((x[1] for x in primes.values()),key=len);assert all(ls==rows[:len(ls)] for bits,ls in primes.values())
 stops=sorted({0,len(rows),*range(8,len(rows),8),*[len(ls) for bits,ls in primes.values()]});parts=[]
 for i,j in zip(stops,stops[1:]):
  name='b'+str(j);ls=rows[i:j];P=L.prod(1,[p for p,a,s in ls]);parts.append((j,name));t+='def '+name+'Rows : List (Nat × Nat × Nat) := ['+','.join('('+','.join(map(str,u))+')' for u in ls)+']\n';t+='def '+name+'Product : Nat := '+str(P)+'\n';t+='private theorem '+name+'Ok : block '+name+'Rows '+name+'Product = true := by decide\n'
 for law,(bits,ls) in sorted(primes.items()):
  names=[n for j,n in parts if j<=len(ls)];assert L.prod(1,[p for p,a,s in ls])>2**bits
  expr=' && '.join(['(block '+n+'Rows '+n+'Product)' for n in names]+['decide (2^'+str(bits)+' < '+'*'.join(n+'Product' for n in names)+')'])
  t+='theorem '+law+'Height : ('+expr+') = true := by\n  rw ['+', '.join(n+'Ok' for n in names)+']\n  decide\n'
 for k,(p,ls) in sorted(receipts.items()):
  for tag,arr in zip('fhuva',ls):
   assert len(arr)<=(1800 if tag=='a' else 900) and all(0<=a<2**44 for a in arr);n=sum(a<<(44*i) for i,a in enumerate(arr));assert [((n>>(44*i))%2**44) for i in range(len(arr))]==arr;t+='def '+k+tag+' : Nat := '+hex(n)+'\n'
  t+='theorem '+k+' : gate '+str(p)+' '+' '.join(k+s for s in 'fhuva')+' = true := by decide\n';print('full undetected width-ten suffix bounded arithmetic certificate',k,sha256(repr(ls).encode()).hexdigest(),flush=True)
 t+='end RKCert.Portable.SDIRK8UndetectedLastFiveSuffixExcluded\nend\n';emit(ROOT.parents[1]/'lean/RKCert/ReviewedNative'/(NAME+'.lean'),t)
if __name__=='__main__':main()
