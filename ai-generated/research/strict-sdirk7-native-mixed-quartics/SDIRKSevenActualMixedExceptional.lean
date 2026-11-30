module

public import SDIRKSevenQuarticOriginContacts
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Native actual repeated-clock mixed stride-one and stride-two exclusions -/
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch Polynomial
open RKResearch.Certified.SDIRKSeven.Anchored
open scoped Matrix BigOperators

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
def originRear (z v : K) : Fin 3→K := ![z-1-2*v,z-1-v,z-1]

abbrev originSite (i : Fin 3) : Fin 8 := i.succ.natAdd 4

private theorem originSite_rear (i : Fin 3) : originSite i=rearStage i.rev := by
  fin_cases i <;> decide

private theorem originSite_front (i : Fin 3) : (originSite i).rev=frontStage i.rev := by
  fin_cases i <;> decide

omit [CharZero K] in
private theorem originRear_rev (z v : K) (i : Fin 3) :
    originRear z v i=z-(1+(i.rev.val:K)*v) := by
  fin_cases i <;> norm_num [originRear,Fin.rev] <;> ring

variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8→K} {γ : K}

omit [CharZero K] in
private theorem seed_orig_eq (z : K) : seed z A=literalModelSeed (z^2) A := by
  rw [seed_scale]
  rfl

set_option maxHeartbeats 1750000 in
/-- The native correction law at the actual original Z/A clocks.
No arithmetic stride exclusion, distinctness or all-live hypothesis. -/
theorem actual_ZA_origin_correction
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ)
    (hγ : γ≠0) (vis : weightedSeed A b≠0) (hf : A 2 1=0) (hr : rearNearTap γ A b≠0) :
    let z := γ⁻¹
    let a := clock z A 3
    let c := clock z A 4
    let r := originRear z (rearFirstGap γ A)
    originDefect z a r+b 4*((originMask a r).eval c*(literalModelSeed (z^2) A 4+anchorPoly c))=0 := by
  let z := γ⁻¹
  let u := frontFirstGap γ A
  let v := rearFirstGap γ A
  let a := clock z A 3
  let c := clock z A 4
  let r := originRear z v
  let x := literalModelClock false z A
  let g := literalModelSeed (z^2) A
  obtain ⟨x0,x1,x2,g0,g1,g2⟩ := actual_literal_zero_front ho ha hd hγ hf
  obtain ⟨_,_,_,ar⟩ := actual_literal_arithmetic_rear ho ha hd hγ vis hr
  have rclock (i : Fin 3) : x (originSite i)=r i := by
    have y := (ar i.rev).1
    change literalModelClock true z A (rearStage i.rev)=1+(i.rev.val:K)*v at y
    rw [←originSite_rear,literalModelClock_rear] at y
    change literalModelClock false z A (originSite i)=originRear z v i
    rw [literalModelClock_front,originRear_rev]
    linear_combination -y
  have xeq := anchorChart_of_slot_reads u a c r x0 x1 x2
    (literalModelClock_front z A 3) (literalModelClock_front z A 4) rclock
  exact literal_origin_correction z u a c r x b g xeq
    (fun j hj=>actual_literal_uniform_power ho false z j hj)
    (fun j hj=>actual_literal_seed_zero_power ho false z (z^2) j hj)
    (by simpa only [seed_orig_eq,g,z] using g0)
    (by simpa only [seed_orig_eq,g,z,u,anchorPairOffset] using g1)
    (by simpa only [seed_orig_eq,g,z,u,anchorPairOffset] using g2)

set_option maxHeartbeats 2200000 in
/-- A/Z uses the original HasOrder for all powers, reflecting and
reindexing only the scalar stages and their original weights. -/
theorem actual_AZ_origin_correction
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ)
    (hγ : γ≠0) (vis : weightedSeed A b≠0) (hf : frontNearTap γ A≠0) (hr : A 6 5=0) :
    let z := γ⁻¹
    let a := literalModelClock true z A 4
    let c := literalModelClock true z A 3
    let r := originRear z (frontFirstGap γ A)
    originDefect z a r+b 3*((originMask a r).eval c*
      (literalModelSeed (SDIRKSix.seed A 7)⁻¹ A 3+anchorPoly c))=0 := by
  let z := γ⁻¹
  let u := rearFirstGap γ A
  let v := frontFirstGap γ A
  let perm : Fin 8≃Fin 8 := Fin.revPerm
  let orig := literalModelClock true z A
  let a := orig 4
  let c := orig 3
  let r := originRear z v
  let x := orig∘perm
  let gOrig := literalModelSeed (SDIRKSix.seed A 7)⁻¹ A
  let β := b∘perm
  let g := gOrig∘perm
  obtain ⟨x0,x1,x2,g0,g1,g2⟩ := actual_literal_zero_rear ho ha hd hγ vis hr
  obtain ⟨_,_,ar⟩ := actual_literal_arithmetic_front ho ha hd hγ hf
  have rclock (i : Fin 3) : x (originSite i)=r i := by
    change literalModelClock true z A (originSite i).rev=originRear z v i
    have y := (ar i.rev).1
    change literalModelClock false z A (frontStage i.rev)=1+(i.rev.val:K)*v at y
    rw [originSite_front,literalModelClock_rear,←literalModelClock_front,y,originRear_rev]
  have xeq : x=anchorChart u a c r := anchorChart_of_slot_reads u a c r x0 x1 x2 rfl rfl rclock
  have mass (j : Nat) (hj : j<7) : (∑ i:Fin 8,β i*(x i)^j)=uniformMean z (X^j) := by
    calc
      _ = ∑ i:Fin 8,b i*(orig i)^j := perm.sum_comp (fun k=>b k*(orig k)^j)
      _ = _ := actual_literal_uniform_power ho true z j hj
  have seed (j : Nat) (hj : j<5) : (∑ i:Fin 8,(β i*g i)*(x i)^j)=0 := by
    calc
      _ = ∑ i:Fin 8,(b i*gOrig i)*(orig i)^j := perm.sum_comp (fun k=>(b k*gOrig k)*(orig k)^j)
      _ = _ := actual_literal_seed_zero_power ho true z (SDIRKSix.seed A 7)⁻¹ j hj
  exact literal_origin_correction z u a c r x β g xeq mass seed g0 g1 g2

/-- No original Z/A at either exceptional arithmetic stride. In contrast
to an all-distinct collision check, this excludes the actual repeat. -/
theorem no_actual_ZA_quartic_stride (second : Bool)
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ)
    (hγ : γ≠0) (vis : weightedSeed A b≠0) (hf : A 2 1=0) (hr : rearNearTap γ A b≠0)
    (stride : rearFirstGap γ A=quarticStride second) : False := by
  let z := γ⁻¹
  let a := clock z A 3
  let c := clock z A 4
  have sc := actual_ZA_anchored_contacts ho ha hd hγ hf vis hr
  rw [stride] at sc
  obtain ⟨F,ha0,masked⟩ := quartic_contact_centers second (inv_ne_zero hγ) sc
  have eq := actual_ZA_origin_correction ho ha hd hγ vis hf hr
  change originDefect z a (originRear z (rearFirstGap γ A))+
    b 4*((originMask a (originRear z (rearFirstGap γ A))).eval c*
      (literalModelSeed (z^2) A 4+anchorPoly c))=0 at eq
  rw [stride] at eq
  change originDefect z a (quarticRear second z)+
    b 4*((originMask a (quarticRear second z)).eval c*
      (literalModelSeed (z^2) A 4+anchorPoly c))=0 at eq
  have haLocal : a=quarticA second z := ha0
  rw [masked,zero_mul,mul_zero,add_zero,haLocal] at eq
  exact quartic_origin_nonzero second z F eq

theorem no_actual_AZ_quartic_stride (second : Bool)
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ)
    (hγ : γ≠0) (vis : weightedSeed A b≠0) (hf : frontNearTap γ A≠0) (hr : A 6 5=0)
    (stride : frontFirstGap γ A=quarticStride second) : False := by
  let z := γ⁻¹
  let a := literalModelClock true z A 4
  let c := literalModelClock true z A 3
  have sc := actual_AZ_anchored_contacts ho ha hd hγ hf hr
  rw [stride] at sc
  obtain ⟨F,ha0,masked⟩ := quartic_contact_centers second (inv_ne_zero hγ) sc
  have eq := actual_AZ_origin_correction ho ha hd hγ vis hf hr
  change originDefect z a (originRear z (frontFirstGap γ A))+
    b 3*((originMask a (originRear z (frontFirstGap γ A))).eval c*
      (literalModelSeed (SDIRKSix.seed A 7)⁻¹ A 3+anchorPoly c))=0 at eq
  rw [stride] at eq
  change originDefect z a (quarticRear second z)+
    b 3*((originMask a (quarticRear second z)).eval c*
      (literalModelSeed (SDIRKSix.seed A 7)⁻¹ A 3+anchorPoly c))=0 at eq
  have haLocal : a=quarticA second z := ha0
  rw [masked,zero_mul,mul_zero,add_zero,haLocal] at eq
  exact quartic_origin_nonzero second z F eq

theorem no_actual_ZA_exceptional_stride
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ)
    (hγ : γ≠0) (vis : weightedSeed A b≠0) (hf : A 2 1=0) (hr : rearNearTap γ A b≠0)
    (stride : rearFirstGap γ A=1 ∨ rearFirstGap γ A=2) : False := by
  rcases stride with h1|h2
  · exact no_actual_ZA_quartic_stride false ho ha hd hγ vis hf hr h1
  · exact no_actual_ZA_quartic_stride true ho ha hd hγ vis hf hr h2

theorem no_actual_AZ_exceptional_stride
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ)
    (hγ : γ≠0) (vis : weightedSeed A b≠0) (hf : frontNearTap γ A≠0) (hr : A 6 5=0)
    (stride : frontFirstGap γ A=1 ∨ frontFirstGap γ A=2) : False := by
  rcases stride with h1|h2
  · exact no_actual_AZ_quartic_stride false ho ha hd hγ vis hf hr h1
  · exact no_actual_AZ_quartic_stride true ho ha hd hγ vis hf hr h2

#print axioms actual_ZA_origin_correction
#print axioms actual_AZ_origin_correction
#print axioms no_actual_ZA_exceptional_stride
#print axioms no_actual_AZ_exceptional_stride

end
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
