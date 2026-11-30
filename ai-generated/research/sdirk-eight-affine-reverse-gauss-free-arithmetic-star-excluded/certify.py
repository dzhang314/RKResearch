from original import *
from pathlib import Path
import sys,hashlib,json,sympy as sy
root=Path(__file__).resolve().parent
sys.path.insert(0,str(root.parent/'sdirk-eight-undetected-five-active-ordinary-fourth-sixth-eighth'))
from receipt import vec,emit
from flint import nmod_poly
name='SDIRK8AffineQuarticGaussFreeArithmeticStar'
def verify():
 Y,U,K,B,R,g,x,pole=sy.symbols('Y u k b omega g x beta');k=1+2*U-U*U
 assert sy.expand(-(1+U)**2+4*(1+U)-2-k)==sy.expand(-(3-U)**2+4*(3-U)-2-k)==0
 m0=(Y-1)*B;m1=(Y*Y/2-Y)*B+R/2;m2k=K*(Y**3/3-Y*Y)*B+2*K*R/3+(1+K)*(Y-1)*R/3
 J=lambda t:t**3-9*t*t+18*t-6
 assert sy.expand(-3*m2k+12*K*m1-6*K*m0-3*(Y-1)*R-((5*K+4-(K+4)*Y)*R-K*J(Y)*B))==0
 Z=x-pole;c=x-g*U;d=x-g*(2-U);delta=U*(U-1)*(U-2);raw=sy.factor(((2-U)/(c-pole)-U/(d-pole)+2*(U-1)*k/(x-pole))/delta)
 assert sy.cancel(raw+2/Z+2*g*g/(Z*(c-pole)*(d-pole)))==0
 print('exact homogeneous reverse-fourth mask; star secant separated-pole nonzero derivative')
def mod(f,p,v0):
 d=[0]*(f.degrees()[1]+1)
 for (i,j,k,ww,n,t),z in f.to_dict().items():
  assert not any((i,k,ww,n));d[j]=(d[j]+int(z.p)*pow(int(z.q),-1,p)*(v0 if t else 1))%p
 return nmod_poly(d,p)
def main():
 verify();rec={};A,B,aa,bb,QG=source()
 for p,vs in ((30119,(4375,25744)),(30137,(8208,21929))):
  for z in vs:
   a,b,R,S,q=map(lambda f:mod(f,p,z),(aa,bb,A,B,QG));assert (a.degree(),b.degree(),R.degree(),S.degree(),q.degree())==(84,252,120,288,12)
   assert a*q**3==R and b*q**3==S and a.gcd(b)==1
   rec['arithV'+str(z)+'At'+str(p)]=(p,vec(a,b));print('full degree specialization, genuinely divided diagonal pair coprime',p,z,84,252,flush=True)
 emit(root/'receipts.json',json.dumps(rec,sort_keys=True,separators=(',',':'))+'\n')
 T='''module

public import Init

/-! Entire Gauss-free arithmetic-front/star-rear projection over the original quadratic field. -/
@[expose] public section
namespace RKCert.Portable.SDIRK8AffineQuarticGaussFreeArithmeticStar
set_option maxRecDepth 2000
def base : Nat := 1099511627776
def bounded : Nat → Nat → Nat → Bool
  | 0, _, n => n == 0
  | k+1, l, n => n == 0 || (decide (n % base < l) && bounded k l (n >>> 40))
def gate (p f h u v a : Nat) : Bool :=
  decide (2 ≤ p ∧ 512*(p-1)^2 < base) && bounded 256 p f && bounded 256 p h &&
  bounded 256 p u && bounded 256 p v && bounded 512 ((base-2)/p+1) a && (f*u+h*v == 1+p*a)
'''
 for nm,(p,vs) in sorted(rec.items()):
  out=[]
  for j,row in enumerate(vs):
   assert len(row)<=(512 if j==4 else 256) and all(0<=a<2**40 for a in row);out.append(hex(sum(a<<(40*i) for i,a in enumerate(row))))
  T+='theorem '+nm+' : gate '+str(p)+' '+' '.join(out)+' = true := by decide\n';print('exact reduced arithmetic/star diagonal pair',nm,hashlib.sha256(repr(vs).encode()).hexdigest())
 emit(root.parents[1]/'lean/RKCert/ReviewedNative'/(name+'.lean'),T+'end RKCert.Portable.'+name+'\nend\n')
if __name__=='__main__':main()
