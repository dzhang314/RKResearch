from hashlib import sha256
from pathlib import Path
from receipt import emit
from math import prod as prod1
ROOT=Path(__file__).resolve().parent
NAME='SDIRK8OneFrontCoprimeArithmeticHeadsArithmeticRear'
def build(primes,receipts):
 t='''module

public import Init

/-! Both arithmetic opening placements and full arithmetic rear: grade bounds, joint etale splitting, fifth, and physical sixth. -/
@[expose] public section
namespace RKCert.Portable.SDIRK8OneFrontCoprimeArithmeticHeadsArithmeticRear
set_option maxRecDepth 10000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def base : Nat := 17592186044416
def bounded : Nat → Nat → Nat → Bool
  | 0, _, n => n == 0
  | k+1, l, n => if n == 0 then true else decide (n % base < l) && bounded k l (n >>> 44)
def gate (p f h u v a : Nat) : Bool :=
  decide (2 ≤ p ∧ 1700*(p-1)^2 < base) &&
  bounded 850 p f && bounded 850 p h && bounded 850 p u && bounded 850 p v &&
  bounded 1700 ((base-2)/p+1) a && (f*u+h*v == 1+p*a)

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
  name='b'+str(j);ls=rows[i:j];P=prod1([p for p,a,s in ls]);parts.append((j,name));t+='def '+name+'Rows : List (Nat × Nat × Nat) := ['+','.join('('+','.join(map(str,u))+')' for u in ls)+']\n';t+='def '+name+'Product : Nat := '+str(P)+'\n';t+='private theorem '+name+'Ok : block '+name+'Rows '+name+'Product = true := by decide\n'
 for law,(bits,ls) in sorted(primes.items()):
  names=[n for j,n in parts if j<=len(ls)];assert prod1([p for p,a,s in ls])>2**bits
  expr=' && '.join(['(block '+n+'Rows '+n+'Product)' for n in names]+['decide (2^'+str(bits)+' < '+'*'.join(n+'Product' for n in names)+')'])
  t+='theorem '+law+'Height : ('+expr+') = true := by\n  rw ['+', '.join(n+'Ok' for n in names)+']\n  decide\n'
 for k,(p,ls) in sorted(receipts.items()):
  for tag,arr in zip('fhuva',ls):
   assert len(arr)<=(1700 if tag=='a' else 850) and all(0<=a<2**44 for a in arr);n=sum(a<<(44*i) for i,a in enumerate(arr));assert [((n>>(44*i))%2**44) for i in range(len(arr))]==arr;t+='def '+k+tag+' : Nat := '+hex(n)+'\n'
  t+='theorem '+k+' : gate '+str(p)+' '+' '.join(k+s for s in 'fhuva')+' = true := by decide\n';print('arithmetic-head arithmetic-rear staged height and kernel receipt',k,sha256(repr(ls).encode()).hexdigest(),flush=True)
 t+='end RKCert.Portable.SDIRK8OneFrontCoprimeArithmeticHeadsArithmeticRear\nend\n';emit(ROOT.parents[1]/'lean/RKCert/ReviewedNative'/(NAME+'.lean'),t)
