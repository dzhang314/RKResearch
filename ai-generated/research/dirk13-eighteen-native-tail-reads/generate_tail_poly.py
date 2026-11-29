"""Coefficient vectors used for the degree-five interpreted reverse reads."""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "dirk13-eighteen-native-rational-root"))
from sympy import Poly, QQ
import lattice_program as l
a=l.a
k,Y=a.k,a.X
P=a.P.as_expr().subs(a.jz,k)
M=a.M.as_expr().subs(a.jz,k)
def real(z):
    v=QQ.from_sympy(z)
    p,q=v.numerator,v.denominator
    return f'({p}:ℝ)' if q==1 else f'(({p}:ℝ)/{q})'
def ak(e):
    q=Poly(e,k)
    return real(q.nth(0)) if q.degree()<=0 else f'{real(q.nth(0))}+{real(q.nth(1))}*K'
code='''import D13TailBinding
import D13TapSolve
import RKCert.ReviewedNative.GradedColumns
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

namespace RKResearch.Certified.Graded.DIRK13Tail

open D13RationalRoot
open RKResearch.Certified.Graded.DIRK13Density
open D13RationalRoot.PhysicalIntervals (feature_real)
open scoped Matrix
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

abbrev CF := Fin 6→ℝ
def cfEval (Y : ℝ) : CF →ₗ[ℝ] ℝ := row (fun i=>Y^i.val)
def cfPrimitive (Y : ℝ) : CF →ₗ[ℝ] ℝ := row (fun i=>Y^(i.val+1)/((i.val+1:ℕ):ℝ))
def gSc : CF := ![0,0,1,3/2,9/5,2]
def hSc (K Y : ℝ) : CF := ![0,0,0,lambdaH,PAt K Y,CAt K Y]
def cfH (K Y : ℝ) : CF →ₗ[ℝ] ℝ := row (hSc K Y)
'''.splitlines()
for i,e in [('p',P),('m',M),('xp',Y*P)]:
    vals=[ak(Poly(e,Y).nth(j)) for j in range(6)]
    code += [f'def {i}Coeff (K : ℝ) : CF := !['+','.join(vals)+']']
bindings=[('p','pAt','pJ','pT'),('m','mAt','mJ','mT'),('xp',None,'xpJ','xpT')]
for pre,ep,jp,h in bindings:
    for nm,t in [(ep,'cfEval'),(jp,'cfPrimitive'),(h,'cfH')]:
        if nm is None:continue
        args='(K Y : ℝ)'
        val=f'{t} K Y' if t=='cfH' else f'{t} Y'
        code += ['',f'theorem {nm}_cf {args} : {val} ({pre}Coeff K)={nm} K Y := by',
                 f'  norm_num [{t},{pre}Coeff,{nm},row_apply,dotProduct,Fin.sum_univ_succ,hSc,lambdaH,PAt,CAt] <;> ring']
code += '''
theorem xp_cf (K Y : ℝ) : cfEval Y (xpCoeff K)=Y*pAt K Y := by
  norm_num [cfEval,xpCoeff,pAt,row_apply,dotProduct,Fin.sum_univ_succ] <;> ring

def p1Coeff (K eta : ℝ) : CF := pCoeff K+eta • mCoeff K
def p2Coeff (K eta V : ℝ) : CF := xpCoeff K+(eta*V) • mCoeff K

theorem p1_cf (K eta Y : ℝ) : cfEval Y (p1Coeff K eta)=p1At K eta Y := by
  simp only [p1Coeff,map_add,map_smul,smul_eq_mul,pAt_cf,mAt_cf,p1At]
theorem p2_cf (K eta V Y : ℝ) : cfEval Y (p2Coeff K eta V)=p2At K eta V Y := by
  simp only [p2Coeff,map_add,map_smul,smul_eq_mul,xp_cf,mAt_cf,p2At]
theorem j1_cf (K eta Y : ℝ) : cfPrimitive Y (p1Coeff K eta)=jp1At K eta Y := by
  simp only [p1Coeff,map_add,map_smul,smul_eq_mul,pJ_cf,mJ_cf,jp1At]
theorem j2_cf (K eta V Y : ℝ) : cfPrimitive Y (p2Coeff K eta V)=jp2At K eta V Y := by
  simp only [p2Coeff,map_add,map_smul,smul_eq_mul,xpJ_cf,mJ_cf,jp2At]
theorem t1_cf (K eta Y : ℝ) : cfH K Y (p1Coeff K eta)=tp1At K eta Y := by
  simp only [p1Coeff,map_add,map_smul,smul_eq_mul,pT_cf,mT_cf,tp1At]
theorem t2_cf (K eta V Y : ℝ) : cfH K Y (p2Coeff K eta V)=tp2At K eta V Y := by
  simp only [p2Coeff,map_add,map_smul,smul_eq_mul,xpT_cf,mT_cf,tp2At]

theorem p2_clock (K eta V Y : ℝ) :
    Y*p1At K eta Y-p2At K eta V Y=eta*m6At K V Y := by
  unfold p1At p2At m6At
  ring

/-- Each of the first six scalar reads, now applied to an arbitrary
degree-five coefficient vector, at a proper row with raw G-value zero. -/
theorem polynomial_read {n : Nat} (t Y : Fin n→ℝ) (K u H : ℝ)
    (h : ∀ i : Fin 6, row t (Y^i.val) =
      u^(i.val+1)/((i.val+1:ℕ):ℝ)+H*hSc K u i)
    (C : CF) :
    row t (fun j=>cfEval (Y j) C)=cfPrimitive u C+H*cfH K u C := by
  have A : (fun j=>cfEval (Y j) C)=∑ i : Fin 6,C i • (Y^i.val) := by
    funext j
    simp only [cfEval,row_apply,dotProduct,Finset.sum_apply,Pi.smul_apply,Pi.pow_apply,smul_eq_mul]
    exact Finset.sum_congr rfl (fun i _=>mul_comm _ _)
  rw [A,map_sum]
  simp only [map_smul,smul_eq_mul,h,cfPrimitive,cfH,row_apply,dotProduct,
    mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  apply congrArg₂ (·+·)
  · exact Finset.sum_congr rfl (fun _ _=>by ring)
  · exact Finset.sum_congr rfl (fun _ _=>by ring)

end
end RKResearch.Certified.Graded.DIRK13Tail
'''.splitlines()
Path(sys.argv[1]).write_text('\n'.join(code)+'\n')
