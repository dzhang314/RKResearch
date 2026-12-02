module

public import RKEffectivePhysicalPools
import Mathlib.Tactic.Ring

@[expose] public section

/-! # A true off-head raw read forced by paid signed mixed moments -/
namespace RKResearch.Certified.Graded

open scoped BigOperators Classical
noncomputable section

variable {K : Type*} [Field K] {s : ℕ}

/-- An actual weighted head expansion against a separately silent
mixed seed, together with a nonzero second pool on each of its
r head labels, supplies at least r nonzero mixed companion scores.
If the companion pays r moments, another necessary mixed score has
an original raw reading and its scalar coefficient is zero. This
deduction uses neither positivity nor a polynomial degree bound on
the displayed coefficient. -/
theorem raw_mixed_read_outside_weighted_head
    (c b w h g : Fin s→K) (α : K) (coeff : K→K)
    (split : ∀ i,b i*w i=α*h i+coeff (c i)*g i)
    (silent : ∀ a,physicalClockPool c (fun i=>h i*w i) a=0)
    (r : ℕ) (positive : 0<r)
    (count : (physicalWeightedClocks c (fun i=>b i*w i)).card=r)
    (second : ∀ a∈physicalWeightedClocks c (fun i=>b i*w i),
      physicalClockPool c (fun i=>b i*w i^2) a≠0)
    (paid : ∀ k<r,(∑ i : Fin s,(g i*w i)*c i^k)=0) :
    ∃ i, b i=0 ∧ g i*w i≠0 ∧
      physicalClockPool c (fun j=>g j*w j) (c i)≠0 ∧ coeff (c i)=0 := by
  let H := physicalWeightedClocks c (fun i=>b i*w i)
  let v : Fin s→K := fun i=>g i*w i
  have pools (a : K) :
      physicalClockPool c (fun i=>b i*w i^2) a=
        α*physicalClockPool c (fun i=>h i*w i) a+coeff a*physicalClockPool c v a := by
    unfold physicalClockPool
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases here : c i=a
    · simp only [ite_eq_left here,v]
      calc
        b i*w i^2=(b i*w i)*w i := by ring
        _=α*(h i*w i)+coeff a*(g i*w i) := by rw [split i,here]; ring
    · simp [here]
  have active (a : K) (ah : a∈H) : physicalClockPool c v a≠0 := by
    intro zero
    apply second a ah
    rw [pools,silent,zero,mul_zero,mul_zero,add_zero]
  obtain ⟨a,off,nonzero⟩ : ∃ a,a∉H ∧ physicalClockPool c v a≠0 := by
    by_contra absent
    have bounded : scoredPhysicalClocks c v⊆H := by
      intro a ag
      by_contra off
      exact absent ⟨a,off,mem_scored_physical_clocks.mp ag⟩
    have cardH : H.card=r := count
    have small : (scoredPhysicalClocks c v).card≤r := by
      rw [←cardH]
      exact Finset.card_le_card bounded
    obtain ⟨a,ah⟩ := Finset.card_pos.mp (show 0<H.card by rwa [cardH])
    exact active a ah (all_signed_physical_pools_zero_of_small_score_support c v r small paid a)
  have noRead (i : Fin s) (ci : c i=a) : b i*w i=0 := by
    by_contra read
    exact off (mem_physical_weighted_clocks.mpr ⟨i,ci,read⟩)
  have noSecond : physicalClockPool c (fun i=>b i*w i^2) a=0 := by
    unfold physicalClockPool
    apply Finset.sum_eq_zero
    intro i _
    by_cases ci : c i=a
    · rw [ite_eq_left ci]
      change b i*w i^2=0
      rw [pow_two,←mul_assoc,noRead i ci,zero_mul]
    · rw [ite_eq_right ci]
  have coeff0 : coeff a=0 := by
    rw [pools,silent,mul_zero,zero_add] at noSecond
    exact (mul_eq_zero.mp noSecond).resolve_right nonzero
  obtain ⟨i,ci,read⟩ : ∃ i,c i=a ∧ g i*w i≠0 := by
    by_contra absent
    apply nonzero
    unfold physicalClockPool
    apply Finset.sum_eq_zero
    intro i _
    by_cases ci : c i=a
    · rw [ite_eq_left ci]
      by_contra other
      exact absent ⟨i,ci,other⟩
    · rw [ite_eq_right ci]
  refine ⟨i,(mul_eq_zero.mp (noRead i ci)).resolve_right (mul_ne_zero_iff.mp read).2,read,?_,?_⟩
  · rwa [ci]
  · rwa [ci]

#print axioms raw_mixed_read_outside_weighted_head

end
end RKResearch.Certified.Graded
end
