from terminal import *
from hashlib import sha256
from flint import fmpz_poly
import json,os
NAME='SDIRK8SevenOrdinaryNoTerminalDouble';ROOT=Path(__file__).resolve().parent
def emit(dest,s):
 if os.environ.get('RK8_EMIT')=='1':dest.write_text(s)
 else:assert dest.read_text()==s
def vec(A,B):
 g,c,d=A.xgcd(B);assert g==1 and c*A+d*B==1;p=A.modulus();v=[[int(x) for x in j.coeffs()] for j in (A,B,c,d)];a,b,c,d=map(fmpz_poly,v);n=a*c+b*d-1;assert all(i>=0 and i%p==0 for i in n.coeffs());v.append([int(i//p) for i in n.coeffs()]);return v
def main():
 rec={}
 for p,v,u in ((1031,279,316),(5023,849,3020)):
  for i in (4,5):
   for law in DEGS:
    A,B=final(law,i,p,v,u);rec[law+('Ninth' if i==4 else 'Last')+'At'+str(p)]=(p,vec(A,B))
 emit(ROOT/'receipts.json',json.dumps(rec,sort_keys=True,separators=(',',':'))+'\n')
 t='''module

public import Init

/-! Seven ordinary clocks, separate silent eighth, six distinct named pegs. The sole double is not an endpoint. -/
@[expose] public section
namespace RKCert.Portable.'''+NAME+'''
set_option maxRecDepth 80000
set_option maxHeartbeats 0
def base : Nat := 1099511627776
def bounded : Nat → Nat → Nat → Bool
  | 0, _, n => n == 0
  | k+1, l, n => if n == 0 then true else decide (n % base < l) && bounded k l (n >>> 40)
def gate (p f h u v a : Nat) : Bool :=
  decide (2 ≤ p ∧ 1120*(p-1)^2 < base) &&
  bounded 560 p f && bounded 560 p h && bounded 560 p u && bounded 560 p v &&
  bounded 1120 ((base-2)/p+1) a && (f*u+h*v == 1+p*a)
'''
 for key,(p,ls) in sorted(rec.items()):
  for tag,arr in zip('fhuva',ls):
   assert len(arr)<=(1120 if tag=='a' else 560) and all(0<=x<2**40 for x in arr);n=sum(x<<(40*k) for k,x in enumerate(arr));assert [((n>>(40*k))%(2**40)) for k in range(len(arr))]==arr;t+='def '+key+tag+' : Nat := '+hex(n)+'\n'
  t+='theorem '+key+' : gate '+str(p)+' '+' '.join(key+x for x in 'fhuva')+' = true := by decide\n';print('bounded base-2^40 Bezout',key,sha256(repr(ls).encode()).hexdigest(),flush=True)
 t+='end RKCert.Portable.'+NAME+'\nend\n';emit(ROOT.parents[1]/'lean/RKCert/ReviewedNative'/(NAME+'.lean'),t)
if __name__=='__main__':main()
