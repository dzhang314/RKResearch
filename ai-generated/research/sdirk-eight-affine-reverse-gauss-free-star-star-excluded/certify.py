from original import *
from pathlib import Path
import sys,hashlib,json,sympy as sy
root=Path(__file__).resolve().parent
sys.path.insert(0,str(root.parent/'sdirk-eight-undetected-five-active-ordinary-fourth-sixth-eighth'))
from receipt import vec,emit
from flint import nmod_poly
name='SDIRK8AffineQuarticGaussFreeStarStar'
def verify():
 Y,U,K,B,R,g,x,pole=sy.symbols('Y u k b omega g x beta');k=1+2*U-U*U
 assert sy.expand(-(1+U)**2+4*(1+U)-2-k)==sy.expand(-(3-U)**2+4*(3-U)-2-k)==0
 m0=(Y-1)*B;m1=(Y*Y/2-Y)*B+R/2;m2k=K*(Y**3/3-Y*Y)*B+2*K*R/3+(1+K)*(Y-1)*R/3
 J=lambda t:t**3-9*t*t+18*t-6
 assert sy.expand(-3*m2k+12*K*m1-6*K*m0-3*(Y-1)*R-((5*K+4-(K+4)*Y)*R-K*J(Y)*B))==0
 Z=x-pole;c=x-g*U;d=x-g*(2-U);delta=U*(U-1)*(U-2);raw=sy.factor(((2-U)/(c-pole)-U/(d-pole)+2*(U-1)*k/(x-pole))/delta)
 assert sy.cancel(raw+2/Z+2*g*g/(Z*(c-pole)*(d-pole)))==0
 print('exact homogeneous reverse-fourth mask; star secant separated-pole nonzero derivative')
def mod(f,p):
 return nmod_poly([(int(z.p)%p)*pow(int(z.q),-1,p)%p for z in f.coeffs()],p)
def main():
 verify();rec={}
 for branch in (0,1):
  A,B,G,F,T=arrange(branch);aa,bb=A//G,B//G;assert A==G*aa and B==G*bb and aa.gcd(bb).degree()==0
  for p in (30119,30137):
   a,b,x,y=map(lambda q:mod(q,p),(aa,bb,A,B));assert a.degree()==aa.degree() and b.degree()==bb.degree() and a.gcd(b)==1 and x.degree()==A.degree() and y.degree()==B.degree()
   rec['starLaw'+str(branch)+'At'+str(p)]=(p,vec(a,b))
 emit(root/'receipts.json',json.dumps(rec,sort_keys=True,separators=(',',':'))+'\n')
 T='''module

public import Init

/-! Exact Gauss-free literal star/star projections after all original paid diagonal factors. -/
@[expose] public section
namespace RKCert.Portable.SDIRK8AffineQuarticGaussFreeStarStar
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
  T+='theorem '+nm+' : gate '+str(p)+' '+' '.join(out)+' = true := by decide\n';print('exact reduced star/star diagonal pair',nm,hashlib.sha256(repr(vs).encode()).hexdigest())
 emit(root.parents[1]/'lean/RKCert/ReviewedNative'/(name+'.lean'),T+'end RKCert.Portable.'+name+'\nend\n')
if __name__=='__main__':main()
