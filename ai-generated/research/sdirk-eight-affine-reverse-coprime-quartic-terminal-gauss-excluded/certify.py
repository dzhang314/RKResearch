from fibers import *
from pathlib import Path
import sys,hashlib,sympy as sy
root=Path(__file__).resolve().parent
sys.path.insert(0,str(root.parent/'sdirk-eight-undetected-five-active-ordinary-fourth-sixth-eighth'))
from receipt import crt,vec,emit
name='SDIRK8AffineReverseQuarticTerminalGauss'
def exact():
 g,u,x=sy.symbols('g u x');a=sy.symbols('a:4');r0,r1=sy.symbols('r0 r1');h=lambda z:sum(t*z**i for i,t in enumerate(a));q=lambda z:r0+r1*z;c=x-g*u;d=x-2*g*u;ds=x-g*(2-u);H=-2+u+4*u*u-u**3;J=2+3*u-12*u*u+4*u**3
 B=sy.cancel((h(c)*q(ds)-h(ds)*q(c))/(u-1));C=sy.cancel((H*h(d)*q(c)+J*h(c)*q(d))/u);assert sy.Poly(B,u).degree()==2 and sy.Poly(C,u).degree()==5
 print('symbolic original cubic divided by affine, terminal contact gap bounds: star 2, arithmetic 5')
def main():
 exact();r={}
 for p,vs in ((30119,(4375,25744)),(30137,(8208,21929))):
  assert sy.isprime(p)
  gg=sorted(int(x) for x,n in nmod_poly([1,-20,90,-140,70],p).roots());assert len(gg)==4
  for v,be,fr,re in product(vs,gg,(True,False),(True,False)):
   assert (2*v*v)%p==1;D,rows=work(p,v,be,fr,re,gg);key=('s' if fr else 'a')+('s' if re else 'a')+'Term'+str(be)+'V'+str(v)+'At'+str(p);r[key]=(p,vec(D,crt(D,sorted(rows,key=lambda m:(m[0].degree(),list(map(int,m[0].coeffs())))))))
 assert len(r)==64;emit(root/'receipts.json',json.dumps(r,sort_keys=True,separators=(',',':'))+'\n');t='''module

public import Init

/-! Affine coprime quartic with a real or algebraic Gauss terminal: both actual rear phases. -/
@[expose] public section
namespace RKCert.Portable.SDIRK8AffineReverseQuarticTerminalGauss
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
  t+='theorem '+nm+' : gate '+str(p)+' '+' '.join(ns)+' = true := by decide\n';print('terminal-Gauss paid rear-gap component norm receipt',nm,hashlib.sha256(repr(vs).encode()).hexdigest(),flush=True)
 emit(root.parents[1]/'lean/RKCert/ReviewedNative'/(name+'.lean'),t+'end RKCert.Portable.'+name+'\nend\n')
if __name__=='__main__':main()
