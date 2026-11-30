module
public import SDIRKSevenFourClockFinalGQRead
public import SDIRKSevenCausalPseudoSound
public import SDIRKSevenFourClockGZSound
public import SDIRKSevenSingularSquareMap
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open RKResearch RKResearch.Certified.Graded.SDIRKSeven.Border TowerVector
open scoped BigOperators Matrix

noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 240000
variable {K : Type} [Field K] [CharZero K]
local instance : Arithmetic K := ringArith K
local instance : Arithmetic Int := coeffIntArith
local instance : Arithmetic GVVec := fourGVOps
local instance : Arithmetic GZVec := fourGZOps
local instance (A : Type*) [Arithmetic A] : Arithmetic (List A) := listArith A

theorem fourGPseudoConst_zero (f : ProgramMap GZVec K) (u : K)
    (q p : List GZVec) (q0 : coeffEval f.f u q=0) (p0 : coeffEval f.f u p=0)
    (za : coeffEval f.f u ((fourGPseudoA q p).drop 3)=0)
    (zb : coeffEval f.f u ((fourGPseudoB q p).drop 2)=0) :
    f.f (fourGPseudoConst q p)=0 := by
  let A := fourGPseudoA q p
  let B := fourGPseudoB q p
  have ap : coeffEval f.f u A=0 := causalFixedPseudoRemainder_zero f u p q 9 3 p0 q0
  have bp : coeffEval f.f u B=0 := causalFixedPseudoRemainder_zero f u q A 3 2 q0 ap
  have take (C : List GZVec) (n : Nat) (h : coeffEval f.f u (C.drop n)=0)
      (z : coeffEval f.f u C=0) : coeffEval f.f u (C.take n)=0 := by
    have d := coeffEval_append_shift f.f u (C.take n) (C.drop n)
    rwa [List.take_append_drop,h,mul_zero,add_zero,z,eq_comm] at d
  have ar := take A 3 za ap
  have br := take B 2 zb bp
  rw [coeffEval_fin_getD f.f (numR 0) (map_zero_num f) u _ 3 (List.length_take_le _ _),
    Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ] at ar
  rw [coeffEval_fin_getD f.f (numR 0) (map_zero_num f) u _ 2 (List.length_take_le _ _),
    Fin.sum_univ_succ,Fin.sum_univ_succ] at br
  norm_num [List.getElem?_take] at ar br
  change f.f (A[2]?.getD (numR 0)*(B[0]?.getD (numR 0)⇈2) ⊖
    A[1]?.getD (numR 0)*B[0]?.getD (numR 0)*B[1]?.getD (numR 0)+
    A[0]?.getD (numR 0)*(B[1]?.getD (numR 0)⇈2))=0
  simp only [ProgramMap.mul,ProgramMap.add,ProgramMap.sub,ProgramMap.power,native_pow]
  have n : f.f (B[0]?.getD (numR 0))= -u*f.f (B[1]?.getD (numR 0)) := by linear_combination br
  rw [n]
  simp only [subR,sub_eq_add_neg]
  linear_combination (f.f (B[1]?.getD (numR 0)))^2*ar

theorem no_four_G_arithmetic_contacts {z u v : K} (j : rearGhostCubic v=0) (d : fourClockD z v=0)
    (hQ : causalQ z (arithmeticCoeffs u) (ghostCausalCoeffs v)=0)
    (hP : causalP z (arithmeticCoeffs u) (ghostCausalCoeffs v)=0)
    (tails : fourGTailPassed=true) (weight : GZVec) (n : Int) (nz : n≠0)
    (check : fourGUnitPassed weight n=true) : False := by
  let f := fourGZRead z v j d
  let g := coeffListMap f u
  obtain ⟨q,p⟩ := fourGActualQP_zero j d hQ hP
  have q0 : coeffEval f.f u fourGPolys.1=0 := q
  have p0 : coeffEval f.f u fourGPolys.2=0 := p
  simp only [fourGTailPassed,Bool.and_eq_true] at tails
  have a := coeffEval_of_zero f.f u _ _ tails.1 (fourGZRead_zero z v j d)
  have b := coeffEval_of_zero f.f u _ _ tails.2 (fourGZRead_zero z v j d)
  have e : f.f fourGConst=0 := fourGPseudoConst_zero f u _ _ q0 p0 a b
  have p := fourGZRead_zero z v j d _ check
  change f.f (weight*fourGConst ⊖ (n:GZVec))=0 at p
  simp only [subR,ProgramMap.add,ProgramMap.neg,ProgramMap.mul,ProgramMap.int,e,mul_zero,zero_add,neg_eq_zero] at p
  exact (Int.cast_ne_zero.mpr nz) p

#print axioms no_four_G_arithmetic_contacts
end
end RKResearch.Certified.MixedResidue.AAFour
end
