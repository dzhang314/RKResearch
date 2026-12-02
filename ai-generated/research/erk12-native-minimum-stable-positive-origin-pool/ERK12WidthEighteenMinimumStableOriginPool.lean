module

public import ERK12WidthEighteenMinimumStableOriginFrame
public import ERK12WidthEighteenAlignedStableSevenRawPool
public import ERK12ProtectedClockPools

import Mathlib.Tactic.Ring

@[expose] public section

/-! # Exact raw clock pools in the stable positive-origin frame -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Polynomial RKCert.Endpoint RKCert.Endpoint.WeightedClock
open ERK11BudgetFive ERK12.ProtectedPools
open scoped Matrix Classical

noncomputable section

variable {K : Type*} [Field K]
variable [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- At most three raw h-pools detect exactly the numerical E6 vectors
among the original zero-output coordinates. No clipping of the
original origin, stage deletion, or order of a quotient is involved. -/
theorem actual_minimum_stable_positive_origin_raw_E6_iff_pools
    (ho : HasOrder 12 A b) {t : Fin 18} {U : Submodule K (Fin 18 → K)}
    {w : Fin 18 → K} (F : MinimumStableOriginFrame A b t U w)
    {v : Fin 18 → K} (raw : v ∈ ghostSpace b) :
    v ∈ treeSpace A 6 ↔
      ∀ a, clockCharge (quadraticSeed A b) (reflectedClock A) v a = 0 := by
  let D := F.delayed
  let h := quadraticSeed A b
  let y := reflectedClock A
  constructor
  · intro paid
    have cover : allPoolSites h y v ⊆ weightedSites y (ghostRestrictRow b h) := by
      intro a am
      obtain ⟨i,ai,nz⟩ := clockPool_live_witness (Finset.mem_filter.mp am).2
      have nzV := (mul_ne_zero_iff.mp nz).2
      have rawI := (mul_eq_zero.mp (mem_ghostSpace.mp raw i)).resolve_right nzV
      exact mem_weightedSites.mpr ⟨i,by simpa [ghostRestrictRow,rawI]
        using (mul_ne_zero_iff.mp nz).1,ai⟩
    have cap := Finset.card_le_card cover
    apply clock_pools_zero_of_moments h y v 3 (cap.trans F.rawMarkCap)
    intro k small
    have hw : weightedEval y h (X^k) ∈ back A b 4 := by
      rw [D.hBand 4 (by decide)]
      have lt4 : k < (4 : ℕ) := by omega
      have d4 : (k : WithBot ℕ) < (4 : WithBot ℕ) := by exact_mod_cast lt4
      exact mem_weightedBand.mpr ⟨X^k,(degree_X_pow_le k).trans_lt d4,rfl⟩
    have hz := mem_annih.mp (back_annih ho 6 4 (by decide) hw) v paid
    have e : clockMoment h y v k = row (weightedEval y h (X^k)) v := by
      simp only [clockMoment,row_apply,dotProduct,weightedEval_apply,eval_pow,eval_X]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [e,hz]
  · intro pools
    rw [← annih_annih (treeSpace A 6)]
    apply mem_annih.mpr
    intro z zW
    rw [F.split] at zW
    obtain ⟨s,sB,p,pL,rfl⟩ := Submodule.mem_sup.mp zW
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp pL
    have main : row s v = 0 := by
      rw [D.hBand 4 (by decide)] at sB
      obtain ⟨P,_,rfl⟩ := mem_weightedBand.mp sB
      rw [row_weightedEval_eq_clock_pool_sum]
      exact Finset.sum_eq_zero (fun x _ => by rw [pools x,zero_mul])
    have extra : row (diag b w) v = 0 := by
      change (∑ i,(b i*w i)*v i)=0
      apply Finset.sum_eq_zero
      intro i _
      rw [mul_right_comm,mem_ghostSpace.mp raw i,zero_mul]
    have m0 : row v s = 0 := by rw [row_apply,dotProduct_comm,←row_apply]; exact main
    have m1 : row v (diag b w) = 0 := by rw [row_apply,dotProduct_comm,←row_apply]; exact extra
    rw [map_add,map_smul,m0,m1,smul_zero,add_zero]

/-- The true grade-five stable raw core is tested by the same
at most three pools on anchored raw vectors. The actual origin read must
vanish; it is not silently part of the pure space. -/
theorem actual_minimum_stable_positive_origin_raw_F5_iff_pools
    (strict : ∀ i j, i ≤ j → A i j = 0) (ho : HasOrder 12 A b)
    {t : Fin 18} {U : Submodule K (Fin 18 → K)} {w : Fin 18 → K}
    (F : MinimumStableOriginFrame A b t U w)
    (same : (zeroSpace A 5 ⊓ ghostSpace b : Submodule K (Fin 18 → K)) =
      zeroSpace A 6 ⊓ ghostSpace b)
    {v : Fin 18 → K} (raw : v ∈ ghostSpace b) (anchored : v 0 = 0) :
    v ∈ zeroSpace A 5 ↔
      ∀ a, clockCharge (quadraticSeed A b) (reflectedClock A) v a = 0 := by
  have eq := actual_minimum_stable_positive_origin_raw_E6_iff_pools ho F raw
  constructor
  · intro h
    exact eq.mp (zeroSpace_le_treeSpace A 6 (zeroSpace_mono A (by decide) h))
  · intro p
    have pure := actual_raw_anchored_E6_is_pure strict ho raw anchored (eq.mpr p)
    have inSix : v ∈ (zeroSpace A 6 ⊓ ghostSpace b : Submodule K (Fin 18 → K)) :=
      Submodule.mem_inf.mpr ⟨pure,raw⟩
    rw [←same] at inSix
    exact (Submodule.mem_inf.mp inSix).1

#print axioms actual_minimum_stable_positive_origin_raw_E6_iff_pools
#print axioms actual_minimum_stable_positive_origin_raw_F5_iff_pools

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
