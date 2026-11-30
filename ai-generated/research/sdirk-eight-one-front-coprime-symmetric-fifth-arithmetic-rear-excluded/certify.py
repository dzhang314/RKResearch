from saturate import sat
from chronology import *
from pathlib import Path
import json,hashlib
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent/'sdirk-eight-undetected-five-active-ordinary-fourth-sixth-eighth'))
from receipt import vec,emit,crt
NAME='SDIRK8OneFrontCoprimeSymmetricArithmeticRear'
def emitstock(rec):
 t='''module

public import Init

/-! Unit rear-gap gcd and genuine sixth constraint for the symmetric fifth, arithmetic rear. -/
@[expose] public section
namespace RKCert.Portable.SDIRK8OneFrontCoprimeSymmetricArithmeticRear
set_option maxRecDepth 10000
set_option maxHeartbeats 0
def base : Nat := 1099511627776
def bounds : Nat → Nat → Nat → Bool
  | 0, _, n => n == 0
  | k+1, l, n => n == 0 || (decide (n % base < l) && bounds k l (n >>> 40))
def gate (p f h u v a : Nat) : Bool :=
  decide (2 ≤ p ∧ 700*(p-1)^2 < base) && bounds 350 p f && bounds 350 p h &&
  bounds 350 p u && bounds 350 p v && bounds 700 ((base-2)/p+1) a && (f*u+h*v == 1+p*a)
'''
 for nm,(p,ls) in sorted(rec.items()):
  for k,row in zip('fhuva',ls):
   assert len(row)<=(700 if k=='a' else 350) and all(0<=a<2**40 for a in row);n=sum(a<<(40*i) for i,a in enumerate(row));assert [(n>>(40*j))%2**40 for j in range(len(row))]==row;t+='def '+nm+k+' : Nat := '+hex(n)+'\n'
  t+='theorem '+nm+' : gate '+str(p)+' '+' '.join(nm+k for k in 'fhuva')+' = true := by decide\n';print('symmetric arithmetic rear structural/descendant gate',nm,hashlib.sha256(repr(ls).encode()).hexdigest(),flush=True)
 t+='end RKCert.Portable.'+NAME+'\nend\n';emit(ROOT.parents[1]/'lean/RKCert/ReviewedNative'/(NAME+'.lean'),t)
def main():
 f,r,h=sat();rec={}
 def digest(z):return hashlib.sha256(str([str(t) for t in z.a.coeffs()]+['v']+[str(t) for t in z.b.coeffs()]).encode()).hexdigest()
 print('original arithmetic determinant, paid residual and common pole hashes',*[digest(z) for z in (f,r,h)],flush=True)
 for p,vs in ((20353,(2922,17431)),(28921,(6095,22826))):
  for v in vs:
   assert 2*v*v%p==1;G,a,b=six(p,v,r,f)
   for nm,ls in [('RearGcd',a),('TrueSixth',b)]:rec['v'+str(v)+'At'+str(p)+nm]=(p,vec(G,crt(G,ls)))
 assert len(rec)==8;emit(ROOT/'receipts.json',json.dumps(rec,sort_keys=True,separators=(',',':'))+'\n');emitstock(rec)
if __name__=='__main__':main()
