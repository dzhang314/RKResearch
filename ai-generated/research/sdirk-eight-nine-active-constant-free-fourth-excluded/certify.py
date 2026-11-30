from fibers import *
import hashlib,json
sys.path.insert(0,str(ROOT.parent/'sdirk-eight-undetected-five-active-ordinary-fourth-sixth-eighth'))
from receipt import emit,vec,crt
NAME='SDIRK8NineActiveConstantFreeFourth'
def main():
 rec={}
 for fr in (True,False):irr(fr)
 for p,vs in ((30119,(4375,25744)),(30137,(8208,21929))):
  for v0 in vs:
   assert sy.isprime(p) and 2*v0*v0%p==1
   for fr in (True,False):
    for gg,s in residues(p,v0,fr):
     f,rows=ordinary(p,v0,fr,gg,s);z=vec(f,crt(f,rows));k=('s' if fr else 'a')+'v'+str(v0)+'g'+str(gg)+'At'+str(p);rec[k]=(p,z)
 assert len(rec)==14;emit(ROOT/'receipts.json',json.dumps(rec,sort_keys=True,separators=(',',':'))+'\n')
 t='''module

public import Init

/-! Nine active distinct clocks, constant reverse: original free fourth shape. -/
@[expose] public section
namespace RKCert.Portable.SDIRK8NineActiveConstantFreeFourth
def base : Nat := 1099511627776
def bounded : Nat → Nat → Nat → Bool
  | 0, _, n => n == 0
  | k+1, l, n => n == 0 || (decide (n % base < l) && bounded k l (n >>> 40))
def gate (p f h u v a : Nat) : Bool :=
  decide (2 ≤ p ∧ 120*(p-1)^2 < base) && bounded 60 p f && bounded 60 p h &&
  bounded 60 p u && bounded 60 p v && bounded 120 ((base-2)/p+1) a && (f*u+h*v == 1+p*a)
'''
 for nm,(p,z) in sorted(rec.items()):
  digits=[]
  for key,row in zip('fhuva',z):
   assert len(row)<=(120 if key=='a' else 60) and all(0<=r<2**40 for r in row);n=sum(a<<(40*i) for i,a in enumerate(row));assert [(n>>(40*i))%2**40 for i in range(len(row))]==row;digits.append(hex(n))
  t+='theorem '+nm+' : gate '+str(p)+' '+' '.join(digits)+' = true := by decide\n';print('singular fourth / admissible fifth / both rear arithmetic receipt',nm,hashlib.sha256(repr(z).encode()).hexdigest(),flush=True)
 emit(ROOT.parents[1]/'lean/RKCert/ReviewedNative'/(NAME+'.lean'),t+'end RKCert.Portable.'+NAME+'\nend\n')
if __name__=='__main__':main()
