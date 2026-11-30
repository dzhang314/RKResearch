module
public import SDIRKSevenSingularResidueRead
public import SDIRKSevenSingularSquareBinding
public import SDIRKSevenAAFractionalNormIngress
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open RKResearch.FiniteFreeResidueLift Polynomial
open RKResearch.Certified.Graded.SDIRKSeven.Border
open MonicQuotient (Q root ev red)

noncomputable section
set_option linter.style.haveILetI false
set_option maxHeartbeats 1400000
local instance {R : Type*} [CommRing R] : Arithmetic R := ringArith R
local instance (front : Bool) : Fact (1<singularPrime front) := ⟨singular_prime_gt_one front⟩
variable {K : Type} [Field K] [CharZero K]

theorem singularScaleInt_ne_zero (front : Bool) : singularScaleInt front≠0 := by
  cases front <;> decide

theorem singularUnit_actual_nonzeros (front : Bool) (t : SingularUnitCertificate)
    (cert : singularUnitPassed front t=true) {z u v : K} (ku : arithmeticKappa u=0)
    (hf : singularZRead u z ku (singularDegree30Data front)=0)
    (h : let r := singularGapRawData front
      singularZRead u z ku r.const+v*singularZRead u z ku r.lead=0) :
    singularGuardTape front z u v≠0 ∧ singularGateTape front z u v≠0 := by
  let e := singularTopEv ku front hf
  let R := STopRed front
  let Y := singularYRootR front
  let Z := Y*(t.leadInv:STopR front)
  let U := singularURootR front
  let iv := singularZR front (singularZVecVal t.gapInv)
  let g := singularGapRawData front
  let V := -singularHorner Z U g.const*iv
  let B := STopR front
  obtain ⟨lInv,bInv,gUnit,sUnit⟩ := singularUnitCheck_read front t cert
  have detect (a : STop front) (ha : IsUnit (R a)) : e a≠0 :=
    singularRank60_detect ku front hf a ha
  let x := root (SP front)
  let p := algebraMap SBottom (STop front) (root singularKappaInt)
  have xExact : e x=(singularScaleInt front:K)*z := MonicQuotient.ev_root _ _ _ _
  have xRes : R x=Y := MonicQuotient.red_root _ _
  have uExact : e p=u := by
    rw [show e p=singularKappaEv u ku (root singularKappaInt) from MonicQuotient.ev_algebraMap _ _ _ _ _,
      singularKappaEv_root]
  have uRes : R p=U := by simp [R,p,U,MonicTower.upperRed,MonicQuotient.red_algebraMap,
    MonicQuotient.red_root]
  have linku : JointFraction e R u U := by
    simpa only [uExact,uRes] using JointFraction.point e R p
  have linkY : JointFraction e R ((singularScaleInt front:K)*z) Y := by
    simpa only [xExact,xRes] using JointFraction.point e R x
  have linkL : JointFraction e R (singularScaleInt front:K) (singularScaleInt front:B) :=
    JointFraction.integer e R _
  have linkInv : JointFraction e R ((singularScaleInt front:K)⁻¹) (t.leadInv:B) :=
    JointFraction.invOf e R linkL detect lInv
  have linkZ0 := JointFraction.mul e R linkY linkInv
  have ln : (singularScaleInt front:K)≠0 := Int.cast_ne_zero.mpr (singularScaleInt_ne_zero front)
  have eq0 : ((singularScaleInt front:K)*z)*(singularScaleInt front:K)⁻¹=z := by
    rw [mul_right_comm,mul_inv_cancel₀ ln,one_mul]
  rw [eq0] at linkZ0
  have linkZ : JointFraction e R z Z := linkZ0
  have coeff (c : List (List Int)) :
      JointFraction e R (singularHorner z u c) (singularHorner Z U c) :=
    jointFraction_natural₃ (fun a b _=>singularHorner a b c) e R
      (fun f a b _=>singularHorner_map (ringProgram f) a b c) z u 0 Z U 0 linkZ linku
      (by simpa using JointFraction.integer e R 0)
  have hb : IsUnit (singularHorner Z U g.lead) := isUnit_iff_exists_inv.mpr ⟨iv,bInv⟩
  have ne := JointFraction.nonzero e R (coeff g.lead) detect hb
  have lin : singularHorner z u g.const+v*singularHorner z u g.lead=0 := by
    simpa only [spectralHorner_read ku] using h
  have vv : v= -singularHorner z u g.const*(singularHorner z u g.lead)⁻¹ := by
    apply (eq_mul_inv_iff_mul_eq₀ ne).2
    linear_combination lin
  have vly : JointFraction e R v V := by
    rw [vv]
    exact JointFraction.mul e R (JointFraction.neg e R (coeff g.const))
      (JointFraction.invOf e R (coeff g.lead) detect bInv)
  have a := jointFraction_natural₃ (singularGuardTape front) e R
    (fun f a b c=>singularGuardTape_map (ringProgram f) front a b c) z u v Z U V linkZ linku vly
  have b := jointFraction_natural₃ (singularGateTape front) e R
    (fun f a b c=>singularGateTape_map (ringProgram f) front a b c) z u v Z U V linkZ linku vly
  exact ⟨JointFraction.nonzero e R a detect gUnit,JointFraction.nonzero e R b detect sUnit⟩

#print axioms singularUnit_actual_nonzeros
end
end RKResearch.Certified.MixedResidue.AAFour
end
