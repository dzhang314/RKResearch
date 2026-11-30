from fibers import *
from pathlib import Path
import sys,hashlib,sympy as sy
root=Path(__file__).resolve().parent
sys.path.insert(0,str(root.parent/'sdirk-eight-undetected-five-active-ordinary-fourth-sixth-eighth'))
from receipt import crt,vec,emit
name='SDIRK8AffineReverseMarkedGaussQuartic'
def exact():
 g,u,x=sy.symbols('g u x');a=sy.symbols('a:4');h=lambda z:sum(t*z**i for i,t in enumerate(a));c=x-g*u;d=x-2*g*u;k=1+2*u-u*u;H=-2+u+4*u*u-u**3;J=2+3*u-12*u*u+4*u**3
 b=sy.cancel(((2-u)*h(c)-u*h(x-g*(2-u))+2*(u-1)*k*h(x))/(u*(u-1)*(u-2)))
 c0=sy.cancel((H*h(d)+2*J*h(c)-k*J*h(x))/(u*u))
 assert b==sy.expand(-2*h(x)-g*g*sy.diff(h(x),x,2)+sy.Rational(2,3)*g**3*sy.diff(h(x),x,3)) and sy.Poly(c0,u).degree()==3
 l=1-20*x+90*x*x-140*x**3+70*x**4;L=sy.Poly(l,x);w=sy.Poly(sum(L.nth(j)*x**i/(j-i) for i in range(4) for j in range(i+1,5)),x);assert L.gcd(w).degree()==L.gcd(L.diff()).degree()==0
 print('original generic cubic profile, star reduced grade 0 and arithmetic reduced grade 3; ordinary Gauss derivative and divided difference units')
def main():
 exact();r={}
 for p,vs in ((30119,(4375,25744)),(30137,(8208,21929))):
  assert sy.isprime(p)
  gg=sorted(int(x) for x,n in nmod_poly([1,-20,90,-140,70],p).roots());assert len(gg)==4
  for v,be,fr in product(vs,gg,(True,False)):
   assert (2*v*v)%p==1;D,rows=walk(p,v,be,fr,gg);key=('s' if fr else 'a')+'Mark'+str(be)+'V'+str(v)+'At'+str(p);r[key]=(p,vec(D,crt(D,sorted(rows,key=lambda m:(m[0].degree(),list(map(int,m[0].coeffs())))))))
 assert len(r)==32;emit(root/'receipts.json',json.dumps(r,sort_keys=True,separators=(',',':'))+'\n');t='''module

public import Init

/-! Genuine affine reverse numerator: marked-Gauss quartic, all original components. -/
@[expose] public section
namespace RKCert.Portable.SDIRK8AffineReverseMarkedGaussQuartic
def base : Nat := 1099511627776
def bounded : Nat → Nat → Nat → Bool
  | 0, _, n => n == 0
  | k+1, l, n => n == 0 || (decide (n % base < l) && bounded k l (n >>> 40))
def gate (p f h u v a : Nat) : Bool :=
  decide (2 ≤ p ∧ 12*(p-1)^2 < base) && bounded 6 p f && bounded 6 p h &&
  bounded 6 p u && bounded 6 p v && bounded 12 ((base-2)/p+1) a && (f*u+h*v == 1+p*a)
'''
 for nm,(p,vs) in sorted(r.items()):
  ns=[]
  for j,row in enumerate(vs):
   assert len(row)<=(12 if j==4 else 6) and all(0<=x<2**40 for x in row);ns.append(hex(sum(x<<(i*40) for i,x in enumerate(row))))
  t+='theorem '+nm+' : gate '+str(p)+' '+' '.join(ns)+' = true := by decide\n';print('marked-Gauss diagonal component norm receipt',nm,hashlib.sha256(repr(vs).encode()).hexdigest(),flush=True)
 emit(root.parents[1]/'lean/RKCert/ReviewedNative'/(name+'.lean'),t+'end RKCert.Portable.'+name+'\nend\n')
if __name__=='__main__':main()
