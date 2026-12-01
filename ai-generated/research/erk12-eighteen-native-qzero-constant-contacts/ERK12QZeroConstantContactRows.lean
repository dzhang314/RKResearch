module
public import ERK12QZeroCramerDirections
public import ERK12QZeroPrimitiveCalibration
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.QZeroSquare

open Polynomial CardinalPair
open scoped BigOperators Classical
noncomputable section

theorem dot_first_actual {P : ℝ[X]} (degree : P.natDegree ≤ 4) (a : ℝ) :
    rowDot5 (firstRow realOps a) P.coeff=420*(primitive (X*P)).eval a := by
  rw [rowDot5_as_sum,←primitiveX5_actual_coeffs degree a,primitiveX5,real_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

theorem dot_anchor_actual {P : ℝ[X]} (degree : P.natDegree ≤ 4) (a : ℝ) :
    rowDot5 (anchorRow realOps a) P.coeff=
      420*(primitive (P+C (P.eval 0)*fixedLobattoFive ℝ)).eval a := by
  have ea := real_shifted_primitive_coeffs (P:=P) (n:=5) (k:=0) (by omega) (by decide) a
  simp only [pow_zero,one_mul,Nat.add_zero] at ea
  rw [rowDot5_as_sum]
  have split : (∑ j∈Finset.range 5,anchorRow realOps a j*P.coeff j)=
      (∑ j∈Finset.range 5,P.coeff j*j420 realOps a j)+P.coeff 0*jD realOps a := by
    have extract : (∑ j∈Finset.range 5,P.coeff j*(if j=0 then jD realOps a else 0))=
        P.coeff 0*jD realOps a := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ ne
        rw [ite_eq_right ne,mul_zero]
      · intro none
        exact (none (by decide)).elim
    rw [←extract,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have entry : anchorRow realOps a j=j420 realOps a j+(if j=0 then jD realOps a else (0:ℝ)) := by
      unfold anchorRow
      change j420 realOps a j+(if j=0 then jD realOps a else ((0:Int):ℝ))=_
      rw [Int.cast_zero]
    rw [entry]
    ring
  rw [split,ea,jD_actual,coeff_zero_eq_eval_zero,←smul_eq_C_mul,map_add,map_smul,eval_add,eval_smul,
    smul_eq_mul]
  ring

private theorem factor_coeff_sum_actual {P : ℝ[X]} (degree : P.natDegree ≤ 4) (a x : ℝ) :
    (∑ j∈Finset.range 5,P.coeff j*factorRead realOps a x j)=
      420*(primitive (X*(X-C a)*P)).eval x := by
  have u := real_shifted_primitive_coeffs (P:=P) (n:=5) (k:=2) (by omega) (by decide) x
  have v := real_shifted_primitive_coeffs (P:=P) (n:=5) (k:=1) (by omega) (by decide) x
  have up : (∑ j∈Finset.range 5,P.coeff j*factorRead realOps a x j)=
      (∑ j∈Finset.range 5,P.coeff j*j420 realOps x (j+2))-
        a*(∑ j∈Finset.range 5,P.coeff j*j420 realOps x (j+1)) := by
    rw [Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    change P.coeff j*(j420 realOps x (j+2)-(a*j420 realOps x (j+1)))=_
    ring
  have poly : X*(X-C a)*P=X^2*P-a•(X^1*P) := by
    simp only [smul_eq_C_mul]
    ring
  rw [up,u,v,poly,map_sub,map_smul,eval_sub,eval_smul,smul_eq_mul]
  ring

/-- The constant cross row in the exact determinant program is
the actual F7 contact, scaled by 420². -/
theorem dot_cross_actual {P : ℝ[X]} (degree : P.natDegree ≤ 4) (a b : ℝ) :
    rowDot5 (crossRow realOps a b) P.coeff=
      let f := X*(X-C a)*P
      let H := primitive (X*fixedLobattoFive ℝ)
      420^2*((primitive f).eval a*H.eval b-(primitive f).eval b*H.eval a) := by
  dsimp only
  rw [rowDot5_as_sum]
  have split : (∑ j∈Finset.range 5,crossRow realOps a b j*P.coeff j)=
      (∑ j∈Finset.range 5,P.coeff j*factorRead realOps a a j)*jXD realOps b-
      (∑ j∈Finset.range 5,P.coeff j*factorRead realOps a b j)*jXD realOps a := by
    rw [Finset.sum_mul,Finset.sum_mul,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    change (factorRead realOps a a j*jXD realOps b-factorRead realOps a b j*jXD realOps a)*P.coeff j=_
    ring
  rw [split,factor_coeff_sum_actual degree a a,factor_coeff_sum_actual degree a b,jXD_actual,jXD_actual]
  ring

#print axioms dot_first_actual
#print axioms dot_anchor_actual
#print axioms dot_cross_actual

end
end RKResearch.Certified.Graded.ERK12.QZeroSquare
end
