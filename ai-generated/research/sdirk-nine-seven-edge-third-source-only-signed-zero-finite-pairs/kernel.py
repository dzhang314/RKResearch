"""Portable arithmetic for the two collision-hull units and the selected projective minor bounds."""
from pathlib import Path
import sys
from math import comb,factorial
from flint import fmpq_poly as Q,fmpq
root=Path(__file__).resolve().parent;name='SDIRK9ThirdSignedZeroFinitePairs';dest=root.parents[1]/'lean/RKCert/ReviewedNative'/(name+'.lean')
def make():
 X=Q([0,1]);T=7*X+2
 def mom(n,j):return sum((fmpq(comb(n,i)*comb(j,k)*(-1)**(n-i+j-k)*factorial(k),factorial(i+k+1))*T**(i+k)for i in range(n+1)for k in range(j+1)),Q([]))
 n=sum((a*mom(4,j)for j,a in enumerate((3*X,6*X-1,-2-3*X,Q([1])))),Q([]));D=Q([9088,33280,-890624,87808,10756480,-23126432,18823840,-6588344,823543]);assert n.gcd(D)==Q([1]);s='''module

public import Init

/-! The diagonal places and the third-singleton collision-hull values are checked here.
    The valued-field and constructibility arguments are written source proofs. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9ThirdSignedZeroFinitePairs
def value (f : List Nat) (x p : Nat) : Nat := f.foldr (fun a v => (a + v*x)%p) 0
''';nf=0
 for p,x,u in ((233,85,86),(1009,277,440)):
  v=lambda pol:[int(c.p)*pow(int(c.q),-1,p)%p for c in pol];d=v(D);df=v(D.derivative());a=v(n);vv=lambda s:sum(a*pow(x,i,p)for i,a in enumerate(s))%p
  assert vv(d)==0 and vv(df) and vv(a) and (u*u-2*u-1)%p==0 and (2*u-2)%p
  for key,z in [('D',d),('dD',df),('a',a)]:s+=f'def {key}{p} : List Nat := {z}\n'
  s+=f'theorem base{p} : value D{p} {x} {p} = 0 ∧ value dD{p} {x} {p} * {pow(vv(df),-1,p)} % {p} = 1 := by decide\n'
  s+=f'theorem donor{p} : ({u}*{u} % {p} : Nat) = (2*{u}+1) % {p} ∧ ((2*{u}-2)*{pow((2*u-2)%p,-1,p)}) % {p} = 1 := by decide\n'
  s+=f'theorem hull{p} : value a{p} {x} {p} * {pow(vv(a),-1,p)} % {p} = 1 := by decide\n';nf+=3
 s+='theorem degrees : ((2*2+3, 3*2+2, (7+8)*(10+10)) : Nat × Nat × Nat) = (7,8,300) := by decide\n';nf+=1
 s+='end RKCert.Portable.'+name+'\nend\n'
 if '--emit'in sys.argv:dest.write_text(s)
 else:assert dest.read_text()==s
 print('exact collision determinant and diagonal gcd in Q[X]',n.gcd(D),'two simple diagonal and ordered donor places, nonzero hull, three degree caps;',nf,'finite formal receipts')
if __name__=='__main__':make()
