module
public import RKCert.ReviewedNative.Chronological.PaidMarkRank
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section
namespace RKResearch.Certified.Graded.Chronological
open scoped Classical
noncomputable section

def rootSum (N : ℕ) : ℕ := ∑ k∈Finset.range N,Nat.sqrt k

theorem rootSum_mono : Monotone rootSum := by
  intro a b h
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (fun _ _ _=>Nat.zero_le _)

theorem rootSum_square_succ (r : ℕ) :
    rootSum ((r+1)^2)=rootSum (r^2)+(2*r+1)*r := by
  unfold rootSum
  rw [show (r+1)^2=r^2+(2*r+1) by ring,Finset.sum_range_add]
  have he (k : ℕ) (hk : k∈Finset.range (2*r+1)) : Nat.sqrt (r^2+k)=r :=
    Nat.sqrt_add_eq' r (by have := Finset.mem_range.mp hk; omega)
  rw [show (∑ k∈Finset.range (2*r+1),Nat.sqrt (r^2+k))=
    ∑ k∈Finset.range (2*r+1),r from Finset.sum_congr rfl he]
  simp

theorem rootSum_square_lower (r : ℕ) :
    2*r^3≤3*rootSum (r^2)+3*r^2 := by
  induction r with
  | zero => simp [rootSum]
  | succ r ih =>
    change 2*(r+1)^3≤3*rootSum ((r+1)^2)+3*(r+1)^2
    rw [rootSum_square_succ]
    calc
      2*(r+1)^3=2*r^3+6*r^2+6*r+2 := by ring
      _ ≤ (3*rootSum (r^2)+3*r^2)+6*r^2+6*r+2 := by omega
      _ ≤ 3*(rootSum (r^2)+(2*r+1)*r)+3*(r+1)^2 := by
        rw [show 3*(rootSum (r^2)+(2*r+1)*r)+3*(r+1)^2=
          (3*rootSum (r^2)+3*r^2)+6*r^2+9*r+3 by ring]
        omega

def visibleRootSum (p : ℕ) : ℕ := ∑ j∈Finset.range p,Nat.sqrt (min (j+1) (p-j))

theorem visibleRootSum_lower (p : ℕ) : 2*rootSum (p/2)≤visibleRootSum p := by
  let q := p/2
  have hq : 2*q≤p := by dsimp [q]; omega
  have he : q+(p-2*q)+q=p := by omega
  unfold visibleRootSum rootSum
  change 2*(∑ k∈Finset.range q,Nat.sqrt k)≤_
  rw [← he,Finset.sum_range_add,Finset.sum_range_add]
  have hl (i : ℕ) (hi : i∈Finset.range q) :
      Nat.sqrt i≤Nat.sqrt (min (i+1) (p-i)) := Nat.sqrt_le_sqrt (by have := Finset.mem_range.mp hi; omega)
  -- The reflected last q grades have visible dimension q-i.
  have hr : (∑ i∈Finset.range q,Nat.sqrt (min (q+(p-2*q)+i+1) (p-(q+(p-2*q)+i))))=
      ∑ i∈Finset.range q,Nat.sqrt (q-i) := by
    apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_range.mp hi
    rw [show min (q+(p-2*q)+i+1) (p-(q+(p-2*q)+i))=q-i by omega]
  have href : (∑ i∈Finset.range q,Nat.sqrt i)≤∑ i∈Finset.range q,Nat.sqrt (q-i) := by
    rw [← Finset.sum_range_reflect (fun i=>Nat.sqrt (q-i))]
    apply Finset.sum_le_sum
    intro i hi
    exact Nat.sqrt_le_sqrt (by have := Finset.mem_range.mp hi; omega)
  have hleft := Finset.sum_le_sum (fun i hi=>hl i hi)
  -- Rewrite the total grade count back to p after splitting.
  simp only [he] at *
  rw [hr]
  omega

/-- Integer form of the sharp triangular visible-rank area:
the coefficient 4/3 on floor(sqrt(p/2)) cubed is certified. -/
theorem visibleRootSum_sharp_lower (p : ℕ) :
    let r := Nat.sqrt (p/2)
    4*r^3≤3*visibleRootSum p+6*r^2 := by
  let r := Nat.sqrt (p/2)
  have h₁ := rootSum_square_lower r
  have h₂ : rootSum (r^2)≤rootSum (p/2) := rootSum_mono (Nat.sqrt_le' _)
  have h₃ := visibleRootSum_lower p
  change 4*r^3≤3*visibleRootSum p+6*r^2
  omega


/-- The three-sum argument uses only ordered-field arithmetic, so
square roots of the individual terms are unnecessary. -/
theorem three_sum_cauchy {ι F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (s : Finset ι) (y m H κ : ι→F)
    (hy : ∀ i∈s,0≤y i) (hm : ∀ i∈s,0 < m i) (hH : ∀ i∈s,0 < H i) (hκ : ∀ i∈s,0 < κ i) :
    (∑ i∈s,y i/m i)^2≤
      (∑ i∈s,H i*y i/κ i)*(∑ i∈s,y i*κ i/(m i^2*H i)) := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
  · intro i hi
    exact div_nonneg (mul_nonneg (hH i hi).le (hy i hi)) (hκ i hi).le
  · intro i hi
    exact div_nonneg (mul_nonneg (hy i hi) (hκ i hi).le) (mul_nonneg (sq_nonneg _) (hH i hi).le)
  · intro i hi
    apply le_of_eq
    have hm' := (hm i hi).ne'
    have hH' := (hH i hi).ne'
    have hκ' := (hκ i hi).ne'
    field_simp
    <;> ring

end
end RKResearch.Certified.Graded.Chronological
