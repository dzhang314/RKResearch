module

public import RKCert.ReviewedNative.GradedPrefix
public import RKCert.ReviewedNative.RowAnnihilator

import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # True order from a chronological linear clean read

Unlike a physical-coordinate receiver, the clean read can subtract any
combination of earlier rows. It must read scalar monomials at its stated
clock and annihilate the actual pure room. Advancing it once is a strict
prefix output, not a presumed scalar tableau. -/

namespace RKResearch.Certified.Graded

open RKResearch FiniteRootedTree
open scoped Matrix FiniteRootedTree

variable {K : Type*} [Field K] {s k q : ℕ}
variable {A : Matrix (Fin s) (Fin s) K}

/-- Every entry of the once-advanced read at or after the cut is zero.
No hypothesis is imposed on the read's value at the boundary itself. -/
theorem transpose_read_zero_after_cut (ha : ∀ i j, i≤j → A i j=0)
    (w : Fin s → K) (prior : ∀ i, k < i.val → w i=0) :
    ∀ j, k≤j.val → mat A.transpose w j=0 := by
  intro j hj
  rw [mat_apply, Matrix.mulVec_apply_eq_sum]
  apply Finset.sum_eq_zero
  intro l _
  change A l j*w l=0
  by_cases h : l≤j
  · rw [ha _ _ h,zero_mul]
  · have strict : j < l := lt_of_not_ge h
    rw [prior l (hj.trans_lt (show j.val < l.val from strict)),mul_zero]

/-- An arbitrary compensated clean read at a nonzero clock, supported
through the cut, induces a genuine ordinary order-q method on the
strictly preceding physical prefix after homogeneous scaling. -/
theorem exact_clean_read_prefix_order (ha : ∀ i j, i≤j → A i j=0)
    (hk : k≤s) (w : Fin s → K) (prior : ∀ i, k < i.val → w i=0)
    (x : K) (xn : x≠0)
    (scalar : ∀ n≤q, row w ((nodes A)^n)=x^n)
    (pure : ∀ v∈zeroSpace A q, row w v=0) :
    HasOrder q (x⁻¹ • prefixMatrix A hk)
      (fun j : Fin k => x⁻¹*mat A.transpose w (Fin.castLE hk j)) := by
  intro t ht
  let r := x⁻¹
  let B := prefixMatrix A hk
  let v := mat A.transpose w
  let b : Fin k → K := fun j => r * v (Fin.castLE hk j)
  have residual := pure _ (zeroSpace_mono A ht (rootStageResidual_mem A t))
  change row w (((t.factorial:ℕ):K) • mat A (Φ t A) - (nodes A)^((t.order:ℕ)))=0 at residual
  rw [map_sub,map_smul,smul_eq_mul,scalar _ ht,←Reverse.row_mat_transpose] at residual
  have z : ((t.factorial:ℕ):K) * row v (Φ t A)=x^((t.order:ℕ)) := sub_eq_zero.mp residual
  have scale : r*r^((t.order:ℕ)-1)=r^((t.order:ℕ)) := by
    rw [←pow_succ']
    congr 1
    have := t.order.pos
    omega
  have sum : b ⬝ᵥ Φ t (r • B)=r^((t.order:ℕ))*row v (Φ t A) := by
    unfold B
    rw [Φ_smul,Φ_prefix ha hk,dotProduct]
    simp only [b,Pi.smul_apply,smul_eq_mul,prefixRestrict_apply]
    have term (j:Fin k) :
      r*v (Fin.castLE hk j)*(r^((t.order:ℕ)-1)*Φ t A (Fin.castLE hk j))=
        r^((t.order:ℕ))*(v (Fin.castLE hk j)*Φ t A (Fin.castLE hk j)) := by
      rw [←scale]
      ac_rfl
    rw [Finset.sum_congr rfl (fun j _=>term j),←Finset.mul_sum]
    rw [sum_prefix_zero_tail hk (fun j=>v j*Φ t A j)
      (fun j hj=>by
        change mat A.transpose w j * Φ t A j=0
        rw [transpose_read_zero_after_cut ha w prior j hj,zero_mul])]
    rfl
  change ((t.factorial:ℕ):K)*(b ⬝ᵥ Φ t (r • B))=1
  rw [sum,mul_left_comm,z,←mul_pow]
  simp [r,xn]

end RKResearch.Certified.Graded
