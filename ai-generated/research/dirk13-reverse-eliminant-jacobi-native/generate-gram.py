"""Generate the native integer left-inverse proofs from rational beta moments."""
from fractions import Fraction as F
from math import factorial
from pathlib import Path
S=360360
head='''import Init

namespace RKCert.DIRK13JacobiGram
variable {R : Type u} [Lean.Grind.CommRing R]

def fac : Nat → Nat | 0 => 1 | n+1 => (n+1)*fac n
def scale : Nat := 360360
def numerator (j k : Nat) := scale*fac (k+1)*fac j
def denominator (j k : Nat) := fac (k+j+2)
def betaMoment (j k : Nat) := numerator j k / denominator j k
'''
def invmat(A):
 n=len(A);a=[r[:]+[F(i==j) for j in range(n)] for i,r in enumerate(A)]
 for j in range(n):
  v=a[j][j];assert v;a[j]=[x/v for x in a[j]]
  for i in range(n):
   if i!=j:a[i]=[v-a[i][j]*w for v,w in zip(a[i],a[j])]
 return [r[n:] for r in a]

def arith(n,j):
 m=[F(factorial(k+1)*factorial(j),factorial(k+j+2)) for k in range(2*n-1)];
 v=[int(S*t) for t in m];assert all(r==S*t for r,t in zip(v,m));G=[m[i:i+n] for i in range(n)];A=invmat(G)
 assert all(c.denominator==1 for row in A for c in row);H=[[int(c) for c in row] for row in A]
 assert all(sum(H[i][k]*v[k+l] for k in range(n))==S*(i==l) for i in range(n) for l in range(n))
 return v,H

def part(n,j):
 v,H=arith(n,j);xs=['x'+str(i) for i in range(n)];rows=[' + '.join(str(a)+'*'+x for a,x in zip(v[i:i+n],xs)) for i in range(n)]
 p=f'''\n/-- Exact integrals of X^(k+1)(1-X)^{j}, scaled by 360360. -/
theorem moments{n}{j} :
    (List.range {2*n-1}).map (betaMoment {j}) = {v} ∧
    (List.range {2*n-1}).all (fun k => numerator {j} k % denominator {j} k == 0) = true := by decide

/-- All available monomial moments vanish; the displayed integer inverse
recovers every polynomial coefficient, with no ordering assumption. -/
theorem recover{n}{j} (cancel : ∀ x : R, 360360*x=0 → x=0)
    ({' '.join(xs)} : R)\n'''
 p+=''.join(f'    (h{i} : {row}=0)\n' for i,row in enumerate(rows))+ '    : '+' ∧ '.join(x+'=0' for x in xs)+' := by\n';
 for i in range(n):
  p+=f'  have r{i} : 360360*{xs[i]} = 0 := by\n    calc\n      _ = '+ ' + '.join(f'({a})*({s})' for a,s in zip(H[i],rows))+' := by grind\n      _ = 0 := by rw ['+', '.join(f'h{k}' for k in range(n))+']; grind\n'
 p+='  exact ⟨'+', '.join(f'cancel x{i} r{i}' for i in range(n))+'⟩\n';p+=f'\n#print axioms moments{n}{j}\n#print axioms recover{n}{j}\n';return p
if __name__=='__main__':
 txt=head+''.join(part(n,j) for n,j in ((5,1),(5,2),(5,3),(6,1)))+'\nend RKCert.DIRK13JacobiGram\n';p=Path(__file__).with_name('JacobiGram.lean');
 import sys
 if '--verify' in sys.argv:assert p.read_text()==txt
 else:p.write_text(txt)
