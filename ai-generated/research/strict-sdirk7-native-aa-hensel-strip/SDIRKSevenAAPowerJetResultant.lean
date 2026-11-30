module
public import SDIRKSevenAAPowerJetSound
public import SDIRKSevenPowerBasisResultant
public import SDIRKSevenAAPowerJetData
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open Polynomial Module
open RKResearch.Certified.CoefficientResultant
open scoped Matrix BigOperators

noncomputable section
set_option maxRecDepth 4096

local instance (d : Nat) : Arithmetic (JetVec d) := jetOps d
local instance {R : Type*} [CommRing R] : Arithmetic R := ringArith R

section Norm
variable {R : Type*} [CommRing R]

theorem powerNorm2_eq_det (a : Matrix (Fin 2) (Fin 2) R) : powerNorm2 a=a.det := by
  rw [Matrix.det_fin_two]
  change a 0 0*a 1 1+ -(a 0 1*a 1 0)=a 0 0*a 1 1-a 0 1*a 1 0
  exact (sub_eq_add_neg _ _).symm

theorem powerNorm3_eq_det (a : Matrix (Fin 3) (Fin 3) R) : powerNorm3 a=a.det := by
  change a 0 0*(a 1 1*a 2 2+ -(a 1 2*a 2 1))+ -(a 0 1*(a 1 0*a 2 2+ -(a 1 2*a 2 0)))+
    a 0 2*(a 1 0*a 2 1+ -(a 1 1*a 2 0))=a.det
  rw [Matrix.det_fin_three]
  ring

theorem smallAbove_eq (j : Fin 4) (b : Fin 3) : smallAbove j b=j.succAbove b := by
  fin_cases j <;> fin_cases b <;> decide

theorem powerNorm4_eq_det (a : Matrix (Fin 4) (Fin 4) R) : powerNorm4 a=a.det := by
  let m := fun j : Fin 4=>powerNorm3 (fun i b : Fin 3=>a i.succ (smallAbove j b))
  change a 0 0*m 0+ -(a 0 1*m 1)+a 0 2*m 2+ -(a 0 3*m 3)=a.det
  have q (j : Fin 4) : m j=(a.submatrix Fin.succ j.succAbove).det := by
    have e : (fun i b : Fin 3=>a i.succ (smallAbove j b))=a.submatrix Fin.succ j.succAbove := by
      funext i b
      change a i.succ (smallAbove j b)=a i.succ (j.succAbove b)
      rw [smallAbove_eq]
    change powerNorm3 (fun i b : Fin 3=>a i.succ (smallAbove j b))=_
    rw [e]
    exact powerNorm3_eq_det _
  simp only [q]
  rw [Matrix.det_succ_row_zero a]
  norm_num [Fin.sum_univ_succ]
  ring

end Norm

section Map
variable {U V : Type*} [Arithmetic U] [Arithmetic V]
attribute [local simp] ProgramMap.add ProgramMap.mul ProgramMap.neg

theorem powerNorm2_map (g : ProgramMap U V) (a : Fin 2→Fin 2→U) :
    g.f (powerNorm2 a)=powerNorm2 (fun i j=>g.f (a i j)) := by simp [powerNorm2]

theorem powerNorm3_map (g : ProgramMap U V) (a : Fin 3→Fin 3→U) :
    g.f (powerNorm3 a)=powerNorm3 (fun i j=>g.f (a i j)) := by simp [powerNorm3]

theorem powerNorm4_map (g : ProgramMap U V) (a : Fin 4→Fin 4→U) :
    g.f (powerNorm4 a)=powerNorm4 (fun i j=>g.f (a i j)) := by simp [powerNorm4,powerNorm3_map]

end Map

theorem powerNorm2_read {d : Nat} (rel h : PowerVec d 0)
    (cert : jetZero (powerNorm2 (fun (i j : Fin 2)=>powerMulH rel h i.val j.val))=true) :
    (Algebra.leftMulMatrix (powBasis rel) ((powerEval rel) h)).det=0 := by
  have h0 := jetRead_zero _ cert
  rw [powerNorm2_map] at h0
  simp_rw [powerMul_read rel h] at h0
  have M : (fun i j=>(powBasis rel).repr ((powRoot rel)^i.val*(powerEval rel) h) j) =
      (Algebra.leftMulMatrix (powBasis rel) ((powerEval rel) h)).transpose := by
    funext i j
    rw [Matrix.transpose_apply,Algebra.leftMulMatrix_eq_repr_mul,powBasis_pow,mul_comm]
  rw [M,powerNorm2_eq_det,Matrix.det_transpose] at h0
  exact h0

theorem powerNorm4_read {d : Nat} (rel h : PowerVec d 2)
    (cert : jetZero (powerNorm4 (fun (i j : Fin 4)=>powerMulH rel h i.val j.val))=true) :
    (Algebra.leftMulMatrix (powBasis rel) ((powerEval rel) h)).det=0 := by
  have h0 := jetRead_zero _ cert
  rw [powerNorm4_map] at h0
  simp_rw [powerMul_read rel h] at h0
  have M : (fun i j=>(powBasis rel).repr ((powRoot rel)^i.val*(powerEval rel) h) j) =
      (Algebra.leftMulMatrix (powBasis rel) ((powerEval rel) h)).transpose := by
    funext i j
    rw [Matrix.transpose_apply,Algebra.leftMulMatrix_eq_repr_mul,powBasis_pow,mul_comm]
  rw [M,powerNorm4_eq_det,Matrix.det_transpose] at h0
  exact h0

/-- Actual integral determinant, paid by F=0 in the literal small quotient
and a singular multiplication matrix of the other literal residue. -/
theorem translated_power_dvd_of_small_monic_norm {d k : Nat} (rel : PowerVec d k) (rev : Bool)
    (tag : Int) (rank : k+2≤30)
    (f : powerZero (powerTape rel rev tag primaryFCoeffs 30)=true)
    (h : (Algebra.leftMulMatrix (powBasis rel)
      ((powerEval rel) (powerTape rel rev tag secondaryHCoeffs 92))).det=0) :
    ((X:ℤ[X])-C tag)^(d+2)∣aaJointResultant := by
  let ev := jetShiftEval tag (d+2)
  let F := fun i=>ev (primaryInZ i)
  let H := fun i=>ev (secondaryInZ i)
  have Fzero := powerRead_zero rel _ f
  rw [powerTape_read] at Fzero h
  have z := fixedResultant_zero_of_powerBasis_norm (orientCoeffs rev F) (orientCoeffs rev H) rank
    (powBasis rel) (powRoot rel) (powBasis_pow rel) Fzero h
  have r : fixedResultant F H=0 := by
    cases rev with
    | false => exact z
    | true => exact fixedResultant_zero_of_reverse F H z
  have red : ev aaJointResultant=0 := by
    change fixedResultant F H=0 at r
    rw [show fixedResultant F H=ev aaJointResultant from fixedResultant_map ev primaryInZ secondaryInZ] at r
    exact r
  exact translated_power_dvd_of_jet_zero aaJointResultant tag (d+2) red

theorem translated_power_dvd_of_rank_two_replay {d : Nat} (rel : PowerVec d 0) (rev : Bool) (tag : Int)
    (replay : powerReceipts2 rel rev tag=true) : ((X:ℤ[X])-C tag)^(d+2)∣aaJointResultant := by
  simp only [powerReceipts2,Bool.and_eq_true] at replay
  exact translated_power_dvd_of_small_monic_norm rel rev tag (by decide) replay.1
    (powerNorm2_read rel (powerTape rel rev tag secondaryHCoeffs 92) replay.2)

theorem translated_power_dvd_of_rank_four_replay {d : Nat} (rel : PowerVec d 2) (rev : Bool) (tag : Int)
    (replay : powerReceipts4 rel rev tag=true) : ((X:ℤ[X])-C tag)^(d+2)∣aaJointResultant := by
  simp only [powerReceipts4,Bool.and_eq_true] at replay
  exact translated_power_dvd_of_small_monic_norm rel rev tag (by decide) replay.1
    (powerNorm4_read rel (powerTape rel rev tag secondaryHCoeffs 92) replay.2)

theorem aa_sum_one_pow_dvd_of_replay (r : hensel1Passed=true) : ((X:ℤ[X])-1)^6 ∣ aaJointResultant :=
  translated_power_dvd_of_rank_two_replay (powerRel 4 0 hensel1NegLower) false 1 r

theorem aa_sum_four_pow_dvd_of_replay (r : hensel4Passed=true) : ((X:ℤ[X])-4)^5 ∣ aaJointResultant :=
  translated_power_dvd_of_rank_two_replay (powerRel 3 0 hensel4NegLower) true 4 r

theorem aa_sum_zero_pow_dvd_of_replay (r : hensel0Passed=true) : (X:ℤ[X])^40 ∣ aaJointResultant := by
  simpa only [Int.cast_zero,map_zero,sub_zero] using
    translated_power_dvd_of_rank_four_replay (powerRel 38 2 hensel0NegLower) false 0 r

#print axioms translated_power_dvd_of_small_monic_norm
#print axioms aa_sum_one_pow_dvd_of_replay
#print axioms aa_sum_four_pow_dvd_of_replay
#print axioms aa_sum_zero_pow_dvd_of_replay

end
end RKResearch.Certified.MixedResidue.AAFour
end
