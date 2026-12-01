module
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12

open Polynomial
variable {K : Type*} [Field K] [CharZero K]

private theorem affine_pole_factor (L : K[X]) (Ld : L.natDegree≤1) (Ln : L≠0)
    {s : K} (Ls : L.eval s=0) :
    ∃ k : K,k≠0 ∧ L=C k*(X-C s) := by
  obtain ⟨k,v,rep⟩ := exists_eq_X_add_C_of_natDegree_le_one Ld
  have atS := Ls
  rw [rep,eval_add,eval_mul,eval_C,eval_X,eval_C] at atS
  have kn : k≠0 := by
    intro gone
    rw [gone,zero_mul,zero_add] at atS
    exact Ln (by rw [rep,gone,atS,C_0,zero_mul,add_zero])
  have vrep : v= -(k*s) := by linear_combination atS
  refine ⟨k,kn,?_⟩
  rw [rep,vrep,map_neg,map_mul]
  ring

/-- The affine factor cannot cancel either of the two distinct
poles of this exact polynomial law. If it vanishes at a pole,
its single linear factor cancels first and the residue is 3
instead of 2. This does not use Taylor coefficients or any
unknown real root selector. -/
theorem affine_two_pole_cleared_false (a gamma t : K) (apart : gamma≠1)
    (L : K[X]) (Ld : L.natDegree≤1) (Ln : L≠0)
    (law : (X-C a)*(C 2*(X-C gamma)*L-C 2*(1-X)*L-(1-X)*(X-C gamma)*L.derivative)=
      C t*((1-X)*(X-C gamma)*L)) :
    False := by
  let Y : K[X] := 1-X
  let W : K[X] := X-C gamma
  let E : K[X] := C 2*W*L-C 2*Y*L-Y*W*L.derivative
  change (X-C a)*E=C t*(Y*W*L) at law
  have W0 : W≠0 := X_sub_C_ne_zero _
  have Y0 : Y≠0 := by
    intro gone
    have e := congrArg (fun P : K[X]=>P.eval 0) gone
    simp only [Y,eval_sub,eval_one,eval_X,sub_zero,eval_zero] at e
    exact one_ne_zero e
  have gap : 1-gamma≠0 := sub_ne_zero.mpr apart.symm
  have n2 : (2:K)≠0 := by norm_num
  have n3 : (2:K)+1≠0 := by norm_num
  have atOne : (1:K)=a := by
    apply sub_eq_zero.mp
    by_cases L1 : L.eval 1=0
    · obtain ⟨k,kn,rep⟩ := affine_pole_factor L Ld Ln L1
      have Ly : L=C (-k)*Y := by
        rw [rep]
        simp only [Y,map_neg,C_1]
        ring
      have L' : L.derivative= -(C (-k)) := by
        rw [Ly]
        simp only [Y,derivative_mul,derivative_C,derivative_sub,derivative_one,derivative_X,
          zero_sub,zero_mul,zero_add,mul_neg,mul_one]
      have Erep : E=C (-k)*Y*((C (2:K)+1)*W-C 2*Y) := by
        dsimp only [E]
        rw [L',Ly]
        ring
      have main : (X-C a)*((C (2:K)+1)*W-C 2*Y)=C t*(Y*W) := by
        apply mul_left_cancel₀ (mul_ne_zero (C_ne_zero.mpr (neg_ne_zero.mpr kn)) Y0)
        rw [Erep,Ly] at law
        linear_combination law
      have atPole := congrArg (fun P : K[X]=>P.eval (1:K)) main
      simp only [Y,W,eval_mul,eval_sub,eval_add,eval_C,eval_X,eval_one,sub_self,
        mul_zero,zero_mul,sub_zero] at atPole
      exact (mul_eq_zero.mp atPole).resolve_right (mul_ne_zero n3 gap)
    · have atPole := congrArg (fun P : K[X]=>P.eval (1:K)) law
      simp only [E,Y,W,eval_mul,eval_sub,eval_C,eval_X,eval_one,sub_self,
        mul_zero,zero_mul,sub_zero] at atPole
      exact (mul_eq_zero.mp atPole).resolve_right (mul_ne_zero (mul_ne_zero n2 gap) L1)
  have atGamma : gamma=a := by
    apply sub_eq_zero.mp
    by_cases Lg : L.eval gamma=0
    · obtain ⟨k,kn,rep⟩ := affine_pole_factor L Ld Ln Lg
      have Lw : L=C k*W := rep
      have L' : L.derivative=C k := by
        rw [Lw]
        simp only [W,derivative_mul,derivative_C,derivative_sub,derivative_X,sub_zero,
          zero_mul,zero_add,mul_one]
      have Erep : E=C k*W*(C 2*W-(C (2:K)+1)*Y) := by
        dsimp only [E]
        rw [L',Lw]
        ring
      have main : (X-C a)*(C 2*W-(C (2:K)+1)*Y)=C t*(Y*W) := by
        apply mul_left_cancel₀ (mul_ne_zero (C_ne_zero.mpr kn) W0)
        rw [Erep,Lw] at law
        linear_combination law
      have atPole := congrArg (fun P : K[X]=>P.eval gamma) main
      simp only [Y,W,eval_mul,eval_sub,eval_add,eval_C,eval_X,eval_one,sub_self,
        mul_zero,zero_mul,sub_zero,zero_sub] at atPole
      exact (mul_eq_zero.mp atPole).resolve_right (neg_ne_zero.mpr (mul_ne_zero n3 gap))
    · have atPole := congrArg (fun P : K[X]=>P.eval gamma) law
      simp only [E,Y,W,eval_mul,eval_sub,eval_C,eval_X,eval_one,sub_self,
        mul_zero,zero_mul,sub_zero,zero_sub] at atPole
      exact (mul_eq_zero.mp atPole).resolve_right (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero n2 gap) Lg))
  exact apart (atGamma.trans atOne.symm)

#print axioms affine_two_pole_cleared_false

end RKResearch.Certified.Graded.ERK12
end
