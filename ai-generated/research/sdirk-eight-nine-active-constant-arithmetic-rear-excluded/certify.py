from fibers import *
import hashlib,json
sys.path.insert(0,str(PACK.parent/'sdirk-eight-undetected-five-active-ordinary-fourth-sixth-eighth'))
from receipt import emit,vec,crt
ROOT=PACK
NAME='SDIRK8NineActiveConstantArithmeticRear'
def main():
 rec={}
 for fr in (True,False):
  subfields(fr);H=core(fr)
  for p,vs in ((30119,(4375,25744)),(30137,(8208,21929))):
   for vv in vs:
    assert sy.isprime(p) and 2*vv*vv%p==1;h0=uni(qmod(H,p,vv));d,e,h1=direct_projection(p,vv,fr);assert h0*h1.leading_coefficient()==h1*h0.leading_coefficient()
    rows=ctrl(p,vv,fr);W=nmod_poly([1],p);roots=[]
    for j,(ft,k) in enumerate(rows):
     R=nmod_poly([-j,1],p);W*=R;assert k%p;roots.append((R,k))
    assert sum(ft.degree() for ft,k in rows)==(1695 if fr else 1776)
    q=vec(W,crt(W,roots));nm=('s' if fr else 'a')+'v'+str(vv)+'At'+str(p);rec[nm]=(p,q);print('all finite component norms / number of irreducible components',p,vv,fr,len(roots),flush=True)
 assert len(rec)==8;emit(ROOT/'receipts.json',json.dumps(rec,sort_keys=True,separators=(',',':'))+'\n')
 t='''module

public import Init

/-! Entire arithmetic-rear constant-reverse nine-site chart: all component norm products. -/
@[expose] public section
namespace RKCert.Portable.SDIRK8NineActiveConstantArithmeticRear
set_option maxRecDepth 5000
set_option maxHeartbeats 0
def base : Nat := 1099511627776
def bounded : Nat → Nat → Nat → Bool
  | 0, _, n => n == 0
  | k+1, l, n => n == 0 || (decide (n % base < l) && bounded k l (n >>> 40))
def gate (p f h u v a : Nat) : Bool :=
  decide (2 ≤ p ∧ 660*(p-1)^2 < base) && bounded 330 p f && bounded 330 p h &&
  bounded 330 p u && bounded 330 p v && bounded 660 ((base-2)/p+1) a && (f*u+h*v == 1+p*a)
'''
 for nm,(p,z) in sorted(rec.items()):
  digits=[]
  for key,row in zip('fhuva',z):
   assert len(row)<=(660 if key=='a' else 330) and all(0<=r<2**40 for r in row);n=sum(a<<(40*i) for i,a in enumerate(row));assert [(n>>(40*i))%2**40 for i in range(len(row))]==row;digits.append(hex(n))
  t+='theorem '+nm+' : gate '+str(p)+' '+' '.join(digits)+' = true := by decide\n';print('ordered irreducible component-norm ledger',nm,hashlib.sha256(repr(z).encode()).hexdigest(),flush=True)
 emit(ROOT.parents[1]/'lean/RKCert/ReviewedNative'/(NAME+'.lean'),t+'end RKCert.Portable.'+NAME+'\nend\n')
if __name__=='__main__':main()
