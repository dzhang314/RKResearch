from sections import *
import hashlib,json
sys.path.insert(0,str(ROOT.parent/'sdirk-eight-undetected-five-active-ordinary-fourth-sixth-eighth'))
from receipt import emit,vec
NAME='SDIRK8NineActiveConstantStarRear'
def main():
 rec={}
 for fr in (True,False):
  fields(fr);S,E,N1,N2,vs=orig(fr);H,qs=remove(fr)
  for p,roots in ((30119,(4375,25744)),(30137,(8208,21929))):
   for v0 in roots:
    assert sy.isprime(p) and 2*v0*v0%p==1;sm,em,am,bm=[qmod(t,p,v0) for t in (S,E,N1,N2)]
    h=uni(qmod(H,p,v0));G=uni(sm.resultant(em,1));A=uni(sm.resultant(am,1));B=uni(sm.resultant(bm,1));assert (G.degree(),A.degree(),B.degree(),h.degree())==(471,1437,1413,297 if fr else 315)
    whole=h
    for nm,q,n in qs:whole*=uni(qmod(q,p,v0))**n
    assert whole*G.leading_coefficient()==G*whole.leading_coefficient();first=A%h;second=B%h
    i=next(i for i in range(p) if h.gcd(first+i*second)==1);k=(first+i*second)%h
    key=('s' if fr else 'a')+'v'+str(v0)+'At'+str(p);rec[key]=(p,vec(h,k));print('generic residual / two actual polynomial projections coprime',fr,p,v0,h.degree(),i,flush=True)
 assert len(rec)==8;emit(ROOT/'receipts.json',json.dumps(rec,sort_keys=True,separators=(',',':'))+'\n')
 t='''module

public import Init

/-! Nine active ordinary sites, constant reverse numerator: the complete star rear. -/
@[expose] public section
namespace RKCert.Portable.SDIRK8NineActiveConstantStarRear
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
  t+='theorem '+nm+' : gate '+str(p)+' '+' '.join(digits)+' = true := by decide\n';print('degree-bounded generic diagonal / physical fifth receipt',nm,hashlib.sha256(repr(z).encode()).hexdigest(),flush=True)
 emit(ROOT.parents[1]/'lean/RKCert/ReviewedNative'/(NAME+'.lean'),t+'end RKCert.Portable.'+NAME+'\nend\n')
if __name__=='__main__':main()
