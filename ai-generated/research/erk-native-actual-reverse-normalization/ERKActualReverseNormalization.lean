module

public import RKCert.ReviewedNative.ReverseClockGain
public import RKCert.ReviewedNative.ReverseTwoNodeNative
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Genuine low residuals and the greatest nonzero reflected weight -/
namespace RKResearch.Certified.Graded.Reverse.TwoNode

open RKResearch
open scoped Matrix Classical BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K] {s p : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K}

abbrev lowNormalizedResidual (A : Matrix (Fin s) (Fin s) K) (b : Fin s→K) (k : ℕ) :=
    (((k+1:ℕ):K)⁻¹ : K) • reflectedStageRow A b k

omit [CharZero K] in
theorem low_reflected_weights_eq_powerWeight (A : Matrix (Fin s) (Fin s) K) (b : Fin s→K) (k : ℕ) :
    reflectedStageWeight A b k=powerWeight (reflectedClock A) b k := by
  ext i; simp [powerWeight,mul_comm]

theorem low_normalized_residual_apply (A : Matrix (Fin s) (Fin s) K) (b : Fin s→K) (k : ℕ)
    (i : Fin s) :
    lowNormalizedResidual A b k i=
      mat A.transpose (powerWeight (reflectedClock A) b k) i -
        (reflectedClock A i)^(k+1)*b i/((k+1:ℕ):K) := by
  have nz : ((k+1:ℕ):K)≠0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  unfold lowNormalizedResidual reflectedStageRow
  rw [smul_sub,smul_smul,inv_mul_cancel₀ nz,one_smul,
    low_reflected_weights_eq_powerWeight,low_reflected_weights_eq_powerWeight]
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,powerWeight,mat_apply,div_eq_mul_inv]
  ring

theorem greatest_reflected_low_pivot (ha : ∀i j,i≤j → A i j=0) (ho : HasOrder p A b)
    (pay : 2≤p) :
    ∃ i : Fin s, reflectedClock A i≠0 ∧ b i≠0 ∧
      (∀ j, i<j → reflectedClock A j*b j=0) ∧
      lowNormalizedResidual A b 1 i= -((2:K)⁻¹)*(reflectedClock A i)^2*b i ∧
      lowNormalizedResidual A b 1 i≠0 := by
  let y := reflectedClock A
  let v := diag y b
  have ht : v≠0 := by
    intro h
    have eq : reflectedProbe A b 0 1 (1 : Fin s→K) = row v 1 := by
      simp only [row_apply,dotProduct,diag_apply,Pi.one_apply,pow_zero,pow_one,mul_one,v]
      exact Finset.sum_congr rfl (fun i _=>mul_comm _ _)
    have e := reflected_power_mass ho 1 (by omega)
    rw [eq,h] at e
    simp at e
  obtain ⟨i,hi⟩ : ∃i,v i≠0 := by by_contra! h; exact ht (funext h)
  let S := Finset.univ.filter (fun j : Fin s=> v j≠0)
  obtain ⟨i,hi,hm⟩ := Finset.exists_max_image S id ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  have hv : y i*b i≠0 := (Finset.mem_filter.mp hi).2
  have before (j : Fin s) (hj : i<j) : v j=0 := by
    by_contra hn
    exact (not_le_of_gt hj) (hm j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩))
  have w1 : powerWeight y b 1=v := by ext j; simp [v,powerWeight]
  have zz : mat A.transpose v i=0 :=
    causal_transpose ha i v (fun j hj=>before j (Fin.rev_lt_rev.mp hj))
  have e : lowNormalizedResidual A b 1 i= -((2:K)⁻¹)*(y i)^2*b i := by
    rw [low_normalized_residual_apply]
    change mat A.transpose (powerWeight y b 1) i- y i^2*b i/2=_
    rw [w1,zz]
    ring
  have nz := mul_ne_zero_iff.mp hv
  have res : lowNormalizedResidual A b 1 i≠0 := by
    rw [e]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (by norm_num))) (pow_ne_zero _ nz.1)) nz.2
  exact ⟨i,nz.1,nz.2,before,e,res⟩


#print axioms low_normalized_residual_apply
#print axioms greatest_reflected_low_pivot

end
end RKResearch.Certified.Graded.Reverse.TwoNode
end
