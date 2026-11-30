module

public import SDIRKSevenRepeatFieldGeometry
public import SDIRKSevenActualMixedExceptional
public import SDIRKSevenRepeatQuotient
public import SDIRKSevenLiteralFourthCardinals
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Original HasOrder exclusions for all genuine mixed repeats -/
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch Polynomial
open RKResearch.Certified.MixedResidue
open scoped Matrix BigOperators

noncomputable section

variable {K : Type*} [Field K] [CharZero K] {A : Matrix (Fin 8) (Fin 8) K}
variable {b : Fin 8→K} {γ : K}

local instance : Arithmetic K := fieldOps K

private theorem repeat_site_rear (i : Fin 3) : repeatPhysicalRear i=rearStage i.rev := by
  fin_cases i <;> decide

private theorem repeat_site_front (i : Fin 3) : (repeatPhysicalRear i).rev=frontStage i.rev := by
  fin_cases i <;> decide

omit [CharZero K] in
private theorem repeat_rear_formula (z v : K) (i : Fin 3) :
    repeatRearModel z v i=z-(1+(i.rev.val:K)*v) := by
  fin_cases i <;> norm_num [repeatRearModel,Fin.rev] <;> ring

set_option maxHeartbeats 3300000 in
/-- A genuine Z/A tableau with nonexceptional stride must have all
eight physical clocks distinct. This is an implication from the
original ordinary order, not an assumption used to get the reads. -/
theorem actual_ZA_injective_of_repeat_certificate
    (certificate : AtomicRepeatCertificate K)
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ)
    (hγ : γ≠0) (vis : weightedSeed A b≠0) (hf : A 2 1=0) (hr : rearNearTap γ A b≠0)
    (h1 : rearFirstGap γ A≠1) (h2 : rearFirstGap γ A≠2) :
    Function.Injective (literalModelClock false γ⁻¹ A) := by
  let z := γ⁻¹
  let u := frontFirstGap γ A
  let v := rearFirstGap γ A
  let a := clock z A 3
  let c := clock z A 4
  let r := repeatRearModel z v
  let x := literalModelClock false z A
  let g := literalModelSeed (z^2) A
  let σ := (z^2*SDIRKSix.seed A 7)/arithmeticH v 1
  have g7 := (terminal_seed_formula ho ha hd hγ).1 vis
  have b5 := actual_rear_weight_live_of_seed ho ha hd hγ g7
  have frontzero : frontNearTap γ A=0 := by simp [frontNearTap,hf]
  have frontZ := (actual_front_phase ho ha hd hγ).resolve_right (fun q=>q.tapLive frontzero)
  have u0 := (actual_front_local_reads ho ha hd hγ).first_ne
  obtain ⟨x0,x1,x2,g0,g1,g2⟩ := actual_literal_zero_front ho ha hd hγ hf
  obtain ⟨_,_,_,ar⟩ := actual_literal_arithmetic_rear ho ha hd hγ vis hr
  have rearClock (i : Fin 3) : x (repeatPhysicalRear i)=r i := by
    have y := (ar i.rev).1
    change literalModelClock true z A (rearStage i.rev)=1+(i.rev.val:K)*v at y
    rw [←repeat_site_rear,literalModelClock_rear] at y
    change literalModelClock false z A (repeatPhysicalRear i)=repeatRearModel z v i
    rw [literalModelClock_front,repeat_rear_formula]
    linear_combination -y
  have rearRef (i : Fin 3) : literalModelClock true z A (rearStage i.rev)=z-r i := by
    rw [←repeat_site_rear,literalModelClock_rear,←literalModelClock_front]
    change z-x (repeatPhysicalRear i)=z-r i
    rw [rearClock]
  have rearSeed (i : Fin 3) : g (repeatPhysicalRear i)=σ*arithmeticH v (z-r i) := by
    have read := (ar i.rev).2
    change literalModelSeed (SDIRKSix.seed A 7)⁻¹ A (rearStage i.rev)=_ at read
    rw [rearRef] at read
    change literalModelSeed (z^2) A (repeatPhysicalRear i)=σ*arithmeticH v (z-r i)
    rw [←literal_seed_ratio_ZA z g7,repeat_site_rear,read]
    simp only [σ,div_eq_mul_inv]
    ring
  have live : MixedRepeatRead z v u a c σ (uniformMean z) (arithmeticH v) x b g := by
    refine ⟨x0,x1,x2,literalModelClock_front z A 3,literalModelClock_front z A 4,rearClock,
      u0,frontZ.first_ne_one,frontZ.first_ne_two,?_,?_,?_,?_,?_,rearSeed⟩
    · exact fun j hj=>actual_literal_uniform_power ho false z j hj
    · exact fun j hj=>actual_literal_seed_zero_power ho false z (z^2) j hj
    · simpa only [literal_scaled_seed_eq,g,z] using g0
    · simpa only [literal_scaled_seed_eq,g,z,u,pureHeadKap] using g1
    · simpa only [literal_scaled_seed_eq,g,z,u,pureHeadKap] using g2
  have proj := actual_ZA_degree30_projection ho ha hd hγ hf b5 hr h1 h2
  have gates := certificate z v proj.spectral proj.spacing_exact
  have raw := actual_ZA_anchored_contacts ho ha hd hγ hf vis hr
  obtain ⟨ea,ec⟩ := anchored_center_reads raw gates.center
  have Aeq : a=spectralCenterLeft z v := ea
  have Ceq : c=spectralCenterRight z v := ec
  apply injective_of_repeat_gates live
  · rw [←fixedReads_eq_pure,Aeq,Ceq]
    exact fixedReads_injective_of_sep _ gates.sep
  · intro j hj
    rw [←repeatDet_pure,←fixedReads_eq_pure,Aeq,Ceq]
    exact gates.dets j (testedHits_of_ne_zero j hj)

set_option maxHeartbeats 3600000 in
/-- All powers below are paid by the original A/Z method; the reverse
chronological index just enumerates the same actual clock/weight sums. -/
theorem actual_AZ_injective_of_repeat_certificate
    (certificate : AtomicRepeatCertificate K)
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ)
    (hγ : γ≠0) (vis : weightedSeed A b≠0) (hf : frontNearTap γ A≠0) (hr : A 6 5=0)
    (h1 : frontFirstGap γ A≠1) (h2 : frontFirstGap γ A≠2) :
    Function.Injective (literalModelClock true γ⁻¹ A) := by
  let z := γ⁻¹
  let u := rearFirstGap γ A
  let v := frontFirstGap γ A
  let perm : Fin 8≃Fin 8 := Fin.revPerm
  let orig := literalModelClock true z A
  let x := orig∘perm
  let a := orig 4
  let c := orig 3
  let r := repeatRearModel z v
  let gOrig := literalModelSeed (SDIRKSix.seed A 7)⁻¹ A
  let g := gOrig∘perm
  let β := b∘perm
  let σ := ((SDIRKSix.seed A 7)⁻¹*γ^2)/arithmeticH v 1
  have g7 := (terminal_seed_formula ho ha hd hγ).1 vis
  have b5 := actual_rear_weight_live_of_seed ho ha hd hγ g7
  have rearzero : rearNearTap γ A b=0 := by simp [rearNearTap,hr]
  have rearZ := (actual_rear_phase ho ha hd hγ b5).resolve_right (fun q=>q.tapLive rearzero)
  have u0 := (actual_rear_local_reads ho ha hd hγ b5).first_ne
  obtain ⟨x0,x1,x2,g0,g1,g2⟩ := actual_literal_zero_rear ho ha hd hγ vis hr
  obtain ⟨_,_,ar⟩ := actual_literal_arithmetic_front ho ha hd hγ hf
  have rearClock (i : Fin 3) : x (repeatPhysicalRear i)=r i := by
    change literalModelClock true z A (repeatPhysicalRear i).rev=repeatRearModel z v i
    have y := (ar i.rev).1
    change literalModelClock false z A (frontStage i.rev)=1+(i.rev.val:K)*v at y
    rw [repeat_site_front,literalModelClock_rear,←literalModelClock_front,y,repeat_rear_formula]
  have yclock (i : Fin 3) : clock z A (frontStage i.rev)=z-r i := by
    have e := rearClock i
    change literalModelClock true z A (repeatPhysicalRear i).rev=r i at e
    rw [repeat_site_front,literalModelClock_rear] at e
    linear_combination -e
  have rearSeed (i : Fin 3) : g (repeatPhysicalRear i)=σ*arithmeticH v (z-r i) := by
    have e := (ar i.rev).2
    rw [literalModelClock_front,yclock] at e
    change literalModelSeed (SDIRKSix.seed A 7)⁻¹ A (repeatPhysicalRear i).rev=_
    rw [repeat_site_front,←literal_seed_ratio_AZ hγ,e]
    simp only [σ,div_eq_mul_inv]
    ring
  have mass (j : Nat) (hj : j<7) : (∑ i:Fin 8,β i*(x i)^j)=uniformMean z (X^j) := by
    calc
      _ = ∑ i:Fin 8,b i*(orig i)^j := perm.sum_comp (fun k=>b k*(orig k)^j)
      _ = _ := actual_literal_uniform_power ho true z j hj
  have seed (j : Nat) (hj : j<5) : (∑ i:Fin 8,(β i*g i)*(x i)^j)=0 := by
    calc
      _ = ∑ i:Fin 8,(b i*gOrig i)*(orig i)^j := perm.sum_comp (fun k=>(b k*gOrig k)*(orig k)^j)
      _ = _ := actual_literal_seed_zero_power ho true z (SDIRKSix.seed A 7)⁻¹ j hj
  have live : MixedRepeatRead z v u a c σ (uniformMean z) (arithmeticH v) x β g :=
    ⟨x0,x1,x2,rfl,rfl,rearClock,u0,rearZ.first_ne_one,rearZ.first_ne_two,mass,seed,g0,g1,g2,rearSeed⟩
  have proj := actual_AZ_degree30_projection ho ha hd hγ hf hr h1 h2
  have gates := certificate z v proj.spectral proj.spacing_exact
  have raw := actual_AZ_anchored_contacts ho ha hd hγ hf hr
  obtain ⟨ea,ec⟩ := anchored_center_reads raw gates.center
  have Aeq : a=spectralCenterLeft z v := ea
  have Ceq : c=spectralCenterRight z v := ec
  have fp : Function.Injective x := by
    apply injective_of_repeat_gates live
    · rw [←fixedReads_eq_pure,Aeq,Ceq]
      exact fixedReads_injective_of_sep _ gates.sep
    · intro j hj
      rw [←repeatDet_pure,←fixedReads_eq_pure,Aeq,Ceq]
      exact gates.dets j (testedHits_of_ne_zero j hj)
  simpa only [x,Function.comp_def,Equiv.apply_symm_apply] using fp.comp perm.symm.injective

/-- From the one finite Boolean, rule out every Z/A repeat. The two
exceptional strides are sent to the independent compiler-free result. -/
theorem no_actual_ZA_repeat_of_literal_replay
    (receipt : repeatPassed=true)
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ)
    (hγ : γ≠0) (vis : weightedSeed A b≠0) (hf : A 2 1=0) (hr : rearNearTap γ A b≠0)
    (repeated : ¬Function.Injective (literalModelClock false γ⁻¹ A)) : False := by
  by_cases h1 : rearFirstGap γ A=1
  · exact no_actual_ZA_exceptional_stride ho ha hd hγ vis hf hr (Or.inl h1)
  by_cases h2 : rearFirstGap γ A=2
  · exact no_actual_ZA_exceptional_stride ho ha hd hγ vis hf hr (Or.inr h2)
  exact repeated (actual_ZA_injective_of_repeat_certificate
    (repeated_certificate_of_literal_replay receipt) ho ha hd hγ vis hf hr h1 h2)

theorem no_actual_AZ_repeat_of_literal_replay
    (receipt : repeatPassed=true)
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ)
    (hγ : γ≠0) (vis : weightedSeed A b≠0) (hf : frontNearTap γ A≠0) (hr : A 6 5=0)
    (repeated : ¬Function.Injective (literalModelClock true γ⁻¹ A)) : False := by
  by_cases h1 : frontFirstGap γ A=1
  · exact no_actual_AZ_exceptional_stride ho ha hd hγ vis hf hr (Or.inl h1)
  by_cases h2 : frontFirstGap γ A=2
  · exact no_actual_AZ_exceptional_stride ho ha hd hγ vis hf hr (Or.inr h2)
  exact repeated (actual_AZ_injective_of_repeat_certificate
    (repeated_certificate_of_literal_replay receipt) ho ha hd hγ vis hf hr h1 h2)

#print axioms actual_ZA_injective_of_repeat_certificate
#print axioms actual_AZ_injective_of_repeat_certificate
#print axioms no_actual_ZA_repeat_of_literal_replay
#print axioms no_actual_AZ_repeat_of_literal_replay

end
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
