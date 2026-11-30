from fibers import *
from pathlib import Path
import sys,hashlib,sympy as sy
root=Path(__file__).resolve().parent
sys.path.insert(0,str(root.parent/'sdirk-eight-undetected-five-active-ordinary-fourth-sixth-eighth'))
from receipt import crt,vec,emit
name='SDIRK8AffineQuarticNonterminalGaussStar'
def exact():
 z,t,g,v=sy.symbols('z t g v');x=1-g;r=4*g-z;L=lambda w:1-20*w+90*w**2-140*w**3+70*w**4;C=sy.div(L(t)-L(z),t-z,t)[0]/70;D=C.subs(t,x)+g*g*(x-r)
 A,B=2+2*v,2-2*v;a,b=(A-1)/2,(B-1)/2;opp=lambda w:C.subs(t,w).subs(z,1-z)
 assert sy.rem(sy.expand(b*opp(g*A)-a*opp(g*B)-2*v*D),2*v*v-1,v)==0 and sy.Poly(D,g).degree()==3
 for B,m in [(2-2*v,0),(3+4*v,(1+6*v)/2)]:
  b=(B-1-m)/2;q=lambda t:b*(g*B-t)*L(g*A)+a*(t-g*A)*L(g*B);d=2*(x-g)-z;K=g*g+2*g*(x-z)-(x-z)**2;F=g*g*C.subs(t,d)*q(x)-K*C.subs(t,x)*q(d)
  small,rr=sy.div(F,x-2*g-z,g);assert sy.expand(rr)==0 and sy.Poly(small,g).degree()==9
 print('original star-star reflected Gauss identity, degree-three trace and two paid degree-nine marked-end projections')
def main():
 exact();r={}
 for p,vs in ((30119,(4375,25744)),(30137,(8208,21929))):
  assert sy.isprime(p)
  gg=sorted(int(x) for x,n in nmod_poly([1,-20,90,-140,70],p).roots());assert len(gg)==4
  for v,be,fr,tm in product(vs,gg,(True,False),(False,True)):
   if fr and not tm:continue
   assert (2*v*v)%p==1;D,rows=pilot(p,v,be,fr,tm,gg);key=('s' if fr else 'a')+('Tail' if tm else 'Middle')+'Mark'+str(be)+'V'+str(v)+'At'+str(p);r[key]=(p,vec(D,crt(D,sorted(rows,key=lambda m:(m[0].degree(),list(map(int,m[0].coeffs())))))))
 assert len(r)==48;emit(root/'receipts.json',json.dumps(r,sort_keys=True,separators=(',',':'))+'\n');t='''module

public import Init

/-! Coprime affine reverse: all nonterminal Gaussian placements, star rear. -/
@[expose] public section
namespace RKCert.Portable.SDIRK8AffineQuarticNonterminalGaussStar
def base : Nat := 1099511627776
def bounded : Nat → Nat → Nat → Bool
  | 0, _, n => n == 0
  | k+1, l, n => n == 0 || (decide (n % base < l) && bounded k l (n >>> 40))
def gate (p f h u v a : Nat) : Bool :=
  decide (2 ≤ p ∧ 24*(p-1)^2 < base) && bounded 12 p f && bounded 12 p h &&
  bounded 12 p u && bounded 12 p v && bounded 24 ((base-2)/p+1) a && (f*u+h*v == 1+p*a)
'''
 for nm,(p,vs) in sorted(r.items()):
  ns=[]
  for j,row in enumerate(vs):
   assert len(row)<=(24 if j==4 else 12) and all(0<=x<2**40 for x in row);ns.append(hex(sum(x<<(i*40) for i,x in enumerate(row))))
  t+='theorem '+nm+' : gate '+str(p)+' '+' '.join(ns)+' = true := by decide\n';print('nonterminal star-rear Gaussian norm receipt',nm,hashlib.sha256(repr(vs).encode()).hexdigest(),flush=True)
 emit(root.parents[1]/'lean/RKCert/ReviewedNative'/(name+'.lean'),t+'end RKCert.Portable.'+name+'\nend\n')
if __name__=='__main__':main()
