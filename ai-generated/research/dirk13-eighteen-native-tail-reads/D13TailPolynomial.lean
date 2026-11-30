module

public import D13TailBinding
public import D13TapSolve
public import RKCert.ReviewedNative.GradedColumns
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination

@[expose] public section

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
def pCoeff (K : ℝ) : CF := ![(0:ℝ),((94325:ℝ)/458796)+((-196000:ℝ)/114699)*K,((1261435:ℝ)/2752776)+((490000:ℝ)/114699)*K,((-946045:ℝ)/1376388)+((-404000:ℝ)/114699)*K,((79775:ℝ)/344097)+((110000:ℝ)/114699)*K,(0:ℝ)]
def mCoeff (K : ℝ) : CF := ![(0:ℝ),((-147:ℝ)/275),((-49:ℝ)/110),((922:ℝ)/275),((-371:ℝ)/110),(1:ℝ)]
def xpCoeff (K : ℝ) : CF := ![(0:ℝ),(0:ℝ),((94325:ℝ)/458796)+((-196000:ℝ)/114699)*K,((1261435:ℝ)/2752776)+((490000:ℝ)/114699)*K,((-946045:ℝ)/1376388)+((-404000:ℝ)/114699)*K,((79775:ℝ)/344097)+((110000:ℝ)/114699)*K]

theorem pAt_cf (K Y : ℝ) : cfEval Y (pCoeff K)=pAt K Y := by
  norm_num [cfEval,pCoeff,pAt,row_apply,dotProduct,Fin.sum_univ_succ,hSc,lambdaH,PAt,CAt] <;> ring

theorem pJ_cf (K Y : ℝ) : cfPrimitive Y (pCoeff K)=pJ K Y := by
  norm_num [cfPrimitive,pCoeff,pJ,row_apply,dotProduct,Fin.sum_univ_succ,hSc,lambdaH,PAt,CAt] <;> ring

theorem pT_cf (K Y : ℝ) : cfH K Y (pCoeff K)=pT K Y := by
  norm_num [cfH,pCoeff,pT,row_apply,dotProduct,Fin.sum_univ_succ,hSc,lambdaH,PAt,CAt] <;> ring

theorem mAt_cf (K Y : ℝ) : cfEval Y (mCoeff K)=mAt K Y := by
  norm_num [cfEval,mCoeff,mAt,row_apply,dotProduct,Fin.sum_univ_succ,hSc,lambdaH,PAt,CAt] <;> ring

theorem mJ_cf (K Y : ℝ) : cfPrimitive Y (mCoeff K)=mJ K Y := by
  norm_num [cfPrimitive,mCoeff,mJ,row_apply,dotProduct,Fin.sum_univ_succ,hSc,lambdaH,PAt,CAt] <;> ring

theorem mT_cf (K Y : ℝ) : cfH K Y (mCoeff K)=mT K Y := by
  norm_num [cfH,mCoeff,mT,row_apply,dotProduct,Fin.sum_univ_succ,hSc,lambdaH,PAt,CAt] <;> ring

theorem xpJ_cf (K Y : ℝ) : cfPrimitive Y (xpCoeff K)=xpJ K Y := by
  norm_num [cfPrimitive,xpCoeff,xpJ,row_apply,dotProduct,Fin.sum_univ_succ,hSc,lambdaH,PAt,CAt] <;> ring

theorem xpT_cf (K Y : ℝ) : cfH K Y (xpCoeff K)=xpT K Y := by
  norm_num [cfH,xpCoeff,xpT,row_apply,dotProduct,Fin.sum_univ_succ,hSc,lambdaH,PAt,CAt] <;> ring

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
