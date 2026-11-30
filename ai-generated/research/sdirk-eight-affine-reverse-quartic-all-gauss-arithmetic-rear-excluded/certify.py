from fibers import *
from pathlib import Path
import sys,hashlib,sympy as sy
root=Path(__file__).resolve().parent
sys.path.insert(0,str(root.parent/'sdirk-eight-undetected-five-active-ordinary-fourth-sixth-eighth'))
from receipt import crt,vec,emit
name='SDIRK8AffineQuarticNonterminalGaussArithmetic'
def exact():
 g,u,x=sy.symbols('g u x');a=sy.symbols('a:4');q0,q1=sy.symbols('q0 q1');C=lambda z:sum(v*z**i for i,v in enumerate(a));Q=lambda z:q0+q1*z;c=x-g*u;d=x-2*g*u;k=1+2*u-u*u;H=-2+u+4*u*u-u**3;J=2+3*u-12*u*u+4*u**3
 A=sy.cancel((C(c)*Q(x)-k*C(x)*Q(c))/u);B=sy.cancel((H*C(d)*Q(x)+k*J*C(x)*Q(d))/u);V=sy.cancel((H*C(d)+2*J*C(c)-k*J*C(x))/(u*u))
 assert sy.expand(B+2*J*A-u*Q(x)*V)==0 and [sy.Poly(z,u).degree() for z in (A,B,V)]==[2,5,3]
 assert sy.expand(A.subs({g:0,u:2}))==sy.expand(V.subs({g:0,u:2}))==0
 assert sy.Poly(A.subs(g,0),u).degree()<2 and sy.Poly(B.subs(g,0),u).degree()<5
 print('original quadratic/quintic and paid cubic arithmetic laws, g=0 finite and infinity determinant cuts')
def main():
 exact();r={}
 for p,vs in ((30119,(4375,25744)),(30137,(8208,21929))):
  assert sy.isprime(p)
  gg=sorted(int(x) for x,n in nmod_poly([1,-20,90,-140,70],p).roots());assert len(gg)==4
  for v,be,fr in product(vs,gg,(True,False)):
   assert (2*v*v)%p==1;out=fib(p,v,be,fr)
   for layout,(D,rows) in out.items():
    key=('s' if fr else 'a')+'Contact'+layout+'Mark'+str(be)+'V'+str(v)+'At'+str(p);r[key]=(p,vec(D,crt(D,sorted(rows,key=lambda m:(m[0].degree(),list(map(int,m[0].coeffs())))))))
 assert len(r)==96;emit(root/'receipts.json',json.dumps(r,sort_keys=True,separators=(',',':'))+'\n');t='''module

public import Init

/-! Coprime affine reverse: all nonterminal Gaussian positions at the arithmetic rear. -/
@[expose] public section
namespace RKCert.Portable.SDIRK8AffineQuarticNonterminalGaussArithmetic
def base : Nat := 1099511627776
def bounded : Nat → Nat → Nat → Bool
  | 0, _, n => n == 0
  | k+1, l, n => n == 0 || (decide (n % base < l) && bounded k l (n >>> 40))
def gate (p f h u v a : Nat) : Bool :=
  decide (2 ≤ p ∧ 64*(p-1)^2 < base) && bounded 32 p f && bounded 32 p h &&
  bounded 32 p u && bounded 32 p v && bounded 64 ((base-2)/p+1) a && (f*u+h*v == 1+p*a)
'''
 for nm,(p,vs) in sorted(r.items()):
  ns=[]
  for j,row in enumerate(vs):
   assert len(row)<=(64 if j==4 else 32) and all(0<=x<2**40 for x in row);ns.append(hex(sum(x<<(i*40) for i,x in enumerate(row))))
  t+='theorem '+nm+' : gate '+str(p)+' '+' '.join(ns)+' = true := by decide\n';print('nonterminal arithmetic-rear Gaussian norm receipt',nm,hashlib.sha256(repr(vs).encode()).hexdigest(),flush=True)
 emit(root.parents[1]/'lean/RKCert/ReviewedNative'/(name+'.lean'),t+'end RKCert.Portable.'+name+'\nend\n')
if __name__=='__main__':main()
