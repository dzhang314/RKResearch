"""Bind the two affine/cubic reverse targets to physical probe-space coefficients."""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "dirk13-eighteen-native-rational-root"))
from sympy import Poly
import lattice_program as l
a = l.a
X, k = a.X, a.k
pre = '''import D13ReverseLiteral
import RKCert.ReviewedNative.DIRK13HermiteProbes
import Mathlib.Tactic.FieldSimp

namespace RKResearch.Certified.Graded.DIRK13Tail

open RKResearch.Certified.Graded.DIRK13Hermite
open scoped Matrix
noncomputable section
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

variable {ι : Type*}
local notation "V" => (ι→ℝ)

theorem affine_span (G H y : V) (a b : ℝ) : a • H+b • (y*H)∈P7 G H y := by
  exact (P7 G H y).add_mem ((P7 G H y).smul_mem _ (Submodule.subset_span (by simp)))
    ((P7 G H y).smul_mem _ (Submodule.subset_span (by simp)))

theorem cubic_span (G H y : V) (a b c d : ℝ) :
    a • H+b • (y*H)+c • (y^2*H)+d • (y^3*H)∈P6 G H y := by
  have h0 : H∈P6 G H y := Submodule.subset_span (by simp)
  have h1 : y*H∈P6 G H y := Submodule.subset_span (by simp)
  have h2 : y^2*H∈P6 G H y := Submodule.subset_span (by simp)
  have h3 : y^3*H∈P6 G H y := Submodule.subset_span (by simp)
  exact (P6 G H y).add_mem
    ((P6 G H y).add_mem ((P6 G H y).add_mem ((P6 G H y).smul_mem _ h0)
      ((P6 G H y).smul_mem _ h1)) ((P6 G H y).smul_mem _ h2)) ((P6 G H y).smul_mem _ h3)

'''.splitlines()
def lit(m):
    return f'({m.p}:ℝ)' if m.q == 1 else f'(({m.p}:ℝ)/{m.q})'
for name,obj in (('PAt',a.B),('CAt',a.C),('RAt',a.R)):
    E=Poly(obj.as_expr().subs(a.jz,k),X)
    cs=[]
    for i in range(E.degree()+1):
        ck=Poly(E.nth(i),k)
        b=lit(ck.nth(0))
        if ck.nth(1):b=f'({b}+{lit(ck.nth(1))}*K)'
        cs.append(b)
    if name=='PAt':
        signal='P7'
        solve='affine_span'
        n=1
    else:
        signal='P6'
        solve='cubic_span'
        n=3
    terms=[cs[0]+' • H']
    for i in range(1,n+1):
        mon='y' if i==1 else f'y^{i}'
        terms.append(f'({cs[i]}/s^{i}) • ({mon}*H)')
    pre+=['',f'theorem {name}_weighted (K s : ℝ) (sn : s≠0) (G H Y y : V) (scale : ∀ i, y i=s*Y i) :',
          f'    H*(fun i=>{name} K (Y i))∈{signal} G H y := by',
          f'  have E : H*(fun i=>{name} K (Y i))='+' + '.join(terms)+' := by',
          '    funext i',
          '    simp only [Pi.mul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.pow_apply,scale]',
          f'    unfold {name}',
          '    field_simp [sn] <;> ring',
          f'  rw [E]',
          f'  exact {solve} _ _ _ '+ ' '.join('_' for _ in cs)]
pre += ['', 'end', 'end RKResearch.Certified.Graded.DIRK13Tail']
Path(sys.argv[1]).write_text('\n'.join(pre)+'\n')
