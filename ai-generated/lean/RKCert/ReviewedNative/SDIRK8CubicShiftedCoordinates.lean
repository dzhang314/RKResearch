module

public import RKCert.ReviewedNative.SDIRK8CubicPhysicalIdentities
public import RKCert.ReviewedNative.GradedShiftedWordPrograms

import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace RKResearch.Certified.Graded.CubicReads
open ShiftedWords
open scoped Matrix
variable {I K : Type*} [Field K] [Fintype I] [DecidableEq I]

def shift (A : Matrix I I K) (g : K) : I→K := nodes A-g • (1:I→K)

theorem edge_apply (A : Matrix I I K) (g : K) (v : I→K) :
    mat (edgeMatrix A g) v=mat A v-g • v := by
  simp only [mat_apply,edgeMatrix,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec]

omit [DecidableEq I] in
theorem shift_square (A : Matrix I I K) (g : K) :
    (shift A g)^2=(nodes A)^2-(2*g) • nodes A+g^2 • (1:I→K) := by
  ext i
  change (nodes A i-g*1)^2=(nodes A i)^2-2*g*nodes A i+g^2*1
  ring

theorem shifted_read (A : Matrix I I K) (g : K) :
    mat (edgeMatrix A g) (shift A g)=mat A (nodes A)-(2*g) • nodes A+g^2 • (1:I→K) := by
  rw [edge_apply,shift,map_sub,map_smul]
  ext i
  change mat A (nodes A) i-g*nodes A i-g*(nodes A i-g*1)=mat A (nodes A) i-2*g*nodes A i+g^2*1
  ring

/-- Denominator-free shift of the parameter-free actual cubic. This is
a matrix identity conditional on just that row equality, with no
triangularity or nonzero output assumptions in the rewriting lemma. -/
theorem recenter (A : Matrix I I K) (g : K)
    (trueCubic : (2:K) • mat A ((nodes A)^2)=mat A (mat A (nodes A))+diag (nodes A) (mat A (nodes A))) :
    (2:K) • mat (edgeMatrix A g) ((shift A g)^2)=
      mat (edgeMatrix A g) (mat (edgeMatrix A g) (shift A g))+
      diag (shift A g) (mat (edgeMatrix A g) (shift A g)) := by
  ext i
  rw [shifted_read,edge_apply,shift_square,edge_apply]
  simp only [map_add,map_sub,map_smul,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.add_apply,
    Pi.pow_apply,Pi.one_apply,diag_apply]
  have c:=congrFun trueCubic i
  change 2*mat A ((nodes A)^2) i=mat A (mat A (nodes A)) i+nodes A i*mat A (nodes A) i at c
  have one : mat A (1:I→K) i=nodes A i := rfl
  have hval : shift A g i=nodes A i-g*1 := rfl
  rw [one,hval]
  linear_combination c

end RKResearch.Certified.Graded.CubicReads
