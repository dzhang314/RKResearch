from transfer import projected,transfer
from pathlib import Path
import sys,hashlib,json
root=Path(__file__).resolve().parent
sys.path.insert(0,str(root.parent/'sdirk-eight-undetected-five-active-ordinary-fourth-sixth-eighth'))
from receipt import vec,emit
name='SDIRK8AffineReverseEntireQuartic'
def main():
 data=projected();rec={}
 for p,vs in ((30119,(4375,25744)),(30137,(8208,21929))):
  for z in vs:
   a,b=transfer(data,p,z);rec['arithV'+str(z)+'At'+str(p)]=(p,vec(a,b))
 emit(root/'receipts.json',json.dumps(rec,sort_keys=True,separators=(',',':'))+'\n')
 T='''module

public import Init

/-! Complete reduced generic diagonal gates for the last affine-T/quartic-S geometry. -/
@[expose] public section
namespace RKCert.Portable.SDIRK8AffineReverseEntireQuartic
set_option maxRecDepth 4000
set_option maxHeartbeats 0
def base : Nat := 1099511627776
def bounded : Nat → Nat → Nat → Bool
  | 0, _, n => n == 0
  | k+1, l, n => n == 0 || (decide (n % base < l) && bounded k l (n >>> 40))
def blocks : Nat → Nat → Nat → Bool
  | 0, _, n => n == 0
  | k+1, l, n => n == 0 || (bounded 48 l (n % (1 <<< 1920)) && blocks k l (n >>> 1920))
def gate (p f h u v a : Nat) : Bool :=
  decide (2 ≤ p ∧ 1152*(p-1)^2 < base) && blocks 12 p f && blocks 12 p h &&
  blocks 12 p u && blocks 12 p v && blocks 24 ((base-2)/p+1) a && (f*u+h*v == 1+p*a)
'''
 for nm,(p,vs) in sorted(rec.items()):
  for j,(tag,row) in enumerate(zip('fhuva',vs)):
   assert len(row)<=(1152 if j==4 else 576) and all(0<=a<2**40 for a in row)
   n=sum(a<<(40*i) for i,a in enumerate(row));T+='def '+nm+tag+' : Nat := '+hex(n)+'\n'
  T+='theorem '+nm+' : gate '+str(p)+' '+' '.join(nm+t for t in 'fhuva')+' = true := by decide\n'
  print('complete retained 572-degree generic diagonal witness',nm,hashlib.sha256(repr(vs).encode()).hexdigest(),flush=True)
 emit(root.parents[1]/'lean/RKCert/ReviewedNative'/(name+'.lean'),T+'end RKCert.Portable.'+name+'\nend\n')
if __name__=='__main__':main()
