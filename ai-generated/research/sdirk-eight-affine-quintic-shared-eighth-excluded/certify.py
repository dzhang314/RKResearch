from transfer import cuts,test
from pathlib import Path
import sys,hashlib,json,sympy as sy
root=Path(__file__).resolve().parent
sys.path.insert(0,str(root.parent/'sdirk-eight-undetected-five-active-ordinary-fourth-sixth-eighth'))
from receipt import vec,emit
from flint import nmod_poly
name='SDIRK8AffineQuinticSharedEighth'
def main():
 rec={}
 for st in (True,False):
  data=cuts(st)
  for p in (20353,28921):
   vs=[v for v in range(p) if 2*v*v%p==1];us=[u for u in range(p) if (4*u**3-12*u*u+3*u+2)%p==0];assert len(vs)==2 and len(us)==3
   for v in vs:
    for u in us:
     a,b=test(data,p,v,u,st);rec[('star' if st else 'arith')+'U'+str(u)+'V'+str(v)+'At'+str(p)]=(p,vec(a,b))
 assert len(rec)==24
 emit(root/'receipts.json',json.dumps(rec,sort_keys=True,separators=(',',':'))+'\n')
 T='''module

public import Init

/-! Genuine non-Gaussian eighth hole of an affine reverse numerator and quintic amplitude. -/
@[expose] public section
namespace RKCert.Portable.SDIRK8AffineQuinticSharedEighth
set_option maxRecDepth 2000
def base : Nat := 1099511627776
def bounded : Nat → Nat → Nat → Bool
  | 0, _, n => n == 0
  | k+1, l, n => n == 0 || (decide (n % base < l) && bounded k l (n >>> 40))
def gate (p f h u v a : Nat) : Bool :=
  decide (2 ≤ p ∧ 384*(p-1)^2 < base) && bounded 192 p f && bounded 192 p h &&
  bounded 192 p u && bounded 192 p v && bounded 384 ((base-2)/p+1) a && (f*u+h*v == 1+p*a)
'''
 for nm,(p,vs) in sorted(rec.items()):
  for j,(tag,row) in enumerate(zip('fhuva',vs)):
   assert len(row)<=(384 if j==4 else 192) and all(0<=a<2**40 for a in row);T+='def '+nm+tag+' : Nat := '+hex(sum(a<<(40*i) for i,a in enumerate(row)))+'\n'
  T+='theorem '+nm+' : gate '+str(p)+' '+' '.join(nm+s for s in 'fhuva')+' = true := by decide\n';print('original shared-eighth reduced diagonal pair',nm,hashlib.sha256(repr(vs).encode()).hexdigest())
 emit(root.parents[1]/'lean/RKCert/ReviewedNative'/(name+'.lean'),T+'end RKCert.Portable.'+name+'\nend\n')
if __name__=='__main__':main()
