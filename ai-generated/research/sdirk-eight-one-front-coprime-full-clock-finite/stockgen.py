from pathlib import Path
from hashlib import sha256
from receipt import emit
def emit_lean(rec):
 name='SDIRK8OneFrontCoprimeFullFiniteData';t='''module

public import Init

/-! Bounded original-calibration front and rear coprimality for a detected, eight-distinct, reverse-silent width-ten sector. -/
@[expose] public section
namespace RKCert.Portable.SDIRK8OneFrontCoprimeFullFiniteData
def base : Nat := 1099511627776
def bounds : Nat → Nat → Nat → Bool
  | 0, _, n => n == 0
  | k+1, l, n => n == 0 || (decide (n % base < l) && bounds k l (n >>> 40))
def gate (p f h u v a : Nat) : Bool :=
  decide (2 ≤ p ∧ 64*(p-1)^2 < base) && bounds 32 p f && bounds 32 p h &&
  bounds 32 p u && bounds 32 p v && bounds 64 ((base-2)/p+1) a && (f*u+h*v == 1+p*a)
'''
 for nm,(p,aa) in sorted(rec.items()):
  ls=[]
  for k,row in zip('fhuva',aa):
   assert len(row)<=(64 if k=='a' else 32) and all(0<=a<2**40 for a in row);n=sum(a<<(40*i) for i,a in enumerate(row));assert [(n>>(40*j))%2**40 for j in range(len(row))]==row;ls.append(hex(n))
  t+='theorem '+nm+' : gate '+str(p)+' '+' '.join(ls)+' = true := by decide\n';print('original front/finite rear checked gate',nm,sha256(repr(aa).encode()).hexdigest())
 t+='end RKCert.Portable.'+name+'\nend\n';emit(Path(__file__).resolve().parents[2]/'lean/RKCert/ReviewedNative'/(name+'.lean'),t)
