from fractions import Fraction as F
from math import factorial
from pathlib import Path
import sys
n='SDIRK9OneMarkVisibility';d=Path(__file__).resolve().parents[2]/'lean/RKCert/ReviewedNative'/(n+'.lean')
def N(f):return [(F(0)if i==0 else f[i-1]/i)-(f[i]if i<len(f)else F())for i in range(len(f)+1)]
def H(f):return [(F(0)if i==0 else f[i-1])-(f[i]if i<len(f)else F())for i in range(len(f)+1)]
def powN(f,n):
 for _ in range(n):f=N(f)
 return f
def emit():
 s='''module

public import Init

/-! Coefficients of the 27 formal marked-word identities and grade arithmetic for the level sweep. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9OneMarkVisibility
structure Coeff where
  m : Int
  i : Int
  w : Int
  e : Int
  l : Int
def valid (a : Coeff) : Bool := a.m*a.w == (a.m-a.i)*a.e + a.i*a.l
'''
 for m in range(1,7):
  e=powN([F(1)],m+1);l=H(powN([F(1)],m));cs=[]
  for i in range(m+1):
   w=powN(H(powN([F(1)],i)),m-i)
   for aa,bb,cc in zip(w,e,l):
    z=[F(factorial(m+1))*t for t in (aa,bb,cc)];assert all(t.denominator==1 for t in z)
    cs.append('⟨'+', '.join(map(str,[m,i]+[int(t)for t in z]))+'⟩')
  s+=f'def cert{m} : List Coeff := [\n  '+',\n  '.join(cs)+']\n'
  s+=f'theorem words{m} : cert{m}.all valid = true := by decide\n'
 s+='''def budgets : Bool := (List.range 7).all fun (k : Nat) => (List.range 7).all fun (m : Nat) =>
  (List.range 8).all fun (j : Nat) =>
    (!(1 ≤ m && m ≤ k && m ≤ j && j < k) || m+1+(6-j)+1 ≤ 8) &&
    (!(1 ≤ m && m ≤ k && k < j) || m+1+(7-j)+1 ≤ 8)
theorem sweep : budgets = true := by decide
end RKCert.Portable.SDIRK9OneMarkVisibility
end
'''
 if '--emit' in sys.argv:d.write_text(s)
 else:assert s==d.read_text()
 print('27 integral coefficient systems grouped by six hop counts, plus the full grade-budget grid')
if __name__=='__main__':emit()
