from original import models,L,Lp,L3,C
from nodal import nodal
from pathlib import Path
from flint import nmod_poly
import json,sys,hashlib
root=Path(__file__).resolve().parent
sys.path.insert(0,str(root.parent/'sdirk-eight-undetected-five-active-ordinary-fourth-sixth-eighth'))
from receipt import vec,emit
name='SDIRK8AffineSingularQuinticNineActiveStarStar'
def verify():
 G=C.gens()[1];u=C.gens()[0];x=1-G;z=x-G;td=70*G**4;tn=G*Lp(z)+L(z)-2*L(x);kn=2*td-tn
 c,d=z-G*u,z+G*u;raw=(1-u)*L(c)-(1+u)*L(d)+2*u*(2-u*u)*L(x)
 assert raw==2*u*(1-u*u)*(td*u*u-tn)
 ln=td*Lp(z)+G*G*tn*L3(z)/6
 for a in (c,d):
  val=(kn*L(x)+ln*(a-x))*(2-u*u)-kn*L(a)
  assert (val%(td*u*u-tn)).is_zero()
 print('original centered star phase identity and both unordered secant evaluations verified',flush=True)
def mod(f,p):
 return nmod_poly([(int(z.p)%p)*pow(int(z.q),-1,p)%p for z in f.coeffs()],p)
def main():
 verify();rec={}
 for lab,raw,f,z in models():
  dd=nodal(lab,f,z)
  for p in (20353,28921):
   a,b=mod(f,p),mod(dd,p);assert a.degree()==f.degree() and b.degree()==dd.degree() and a.gcd(b)==1
   rec[lab+'At'+str(p)]=(p,vec(a,b))
 emit(root/'receipts.json',json.dumps(rec,sort_keys=True,separators=(',',':'))+'\n')
 T='''module

public import Init

/-! Singular nine-active star/star: nonzero true Gaussian determinant on both original diagonal fields. -/
@[expose] public section
namespace RKCert.Portable.SDIRK8AffineSingularQuinticNineActiveStarStar
set_option maxRecDepth 2000
def base : Nat := 1099511627776
def bounded : Nat → Nat → Nat → Bool
  | 0, _, n => n == 0
  | k+1, l, n => n == 0 || (decide (n % base < l) && bounded k l (n >>> 40))
def gate (p f h u v a : Nat) : Bool :=
  decide (2 ≤ p ∧ 256*(p-1)^2 < base) && bounded 128 p f && bounded 128 p h &&
  bounded 128 p u && bounded 128 p v && bounded 256 ((base-2)/p+1) a && (f*u+h*v == 1+p*a)
'''
 for nm,(p,vs) in sorted(rec.items()):
  out=[]
  for j,row in enumerate(vs):
   assert len(row)<=(256 if j==4 else 128) and all(0<=a<2**40 for a in row);out.append(hex(sum(a<<(40*i) for i,a in enumerate(row))))
  T+='theorem '+nm+' : gate '+str(p)+' '+' '.join(out)+' = true := by decide\n';print('exact singular star/star diagonal and reduced determinant',nm,hashlib.sha256(repr(vs).encode()).hexdigest())
 emit(root.parents[1]/'lean/RKCert/ReviewedNative'/(name+'.lean'),T+'end RKCert.Portable.'+name+'\nend\n')
if __name__=='__main__':main()
