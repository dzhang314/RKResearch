module
public import ERK12RawProtectedCyclicCut

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.ProtectedPools

open RKResearch ERK11PaidPrefix ERK11BudgetFive
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]

theorem raw_row_late_zero_of_closed {s n : ℕ} {h v : Fin s→K}
    (late : LateAt n v) (closed : ∀ i : Fin s,n ≤ i.val → h i=0) :
    row h v=0 := by
  rw [row_apply,dotProduct]
  apply Finset.sum_eq_zero
  intro i _
  by_cases before : i.val<n
  · rw [late i before,mul_zero]
  · rw [closed i (Nat.le_of_not_gt before),zero_mul]

/-- Visible top forces the true penultimate h carrier to read one
nonzero cyclic vector. The silent end is handled exactly. -/
theorem raw_penultimate_h_visible {m : ℕ}
    {A : Matrix (Fin (m+2)) (Fin (m+2)) K} {b h v : Fin (m+2)→K}
    (ha : ∀ i j,i≤j→A i j=0) (top : tap A b (m+1) v≠0)
    (pen : h ⟨m,by omega⟩≠0) (last : h (Fin.last (m+1))=0) :
    row h (η A v m)≠0 := by
  let p : Fin (m+2) := ⟨m,by omega⟩
  have h0 : LateAt 0 v := fun _ bad=>(Nat.not_lt_zero _ bad).elim
  have late : LateAt m (η A v m) := by
    simpa only [Nat.zero_add] using h0.pow ha m
  have useful : η A v m p≠0 := by
    intro z
    have zlate := late.next (by omega) z
    have tap0 := zlate.tap_zero (b:=b) ha 1 (by omega)
    rw [tap_then_pow,show 1+m=m+1 by omega] at tap0
    exact top tap0
  have read : row h (η A v m)=h p*η A v m p := by
    rw [row_apply,dotProduct,Finset.sum_eq_single p]
    · intro i _ ni
      by_cases early : i.val<m
      · rw [late i early,mul_zero]
      · have eq : i=Fin.last (m+1) := by
          apply Fin.ext
          have ne : i.val≠m := fun same=>ni (Fin.ext same)
          have im := i.isLt
          exact by simp only [Fin.val_last]; omega
        rw [eq,last,zero_mul]
    · simp
  rw [read]
  exact mul_ne_zero pen useful

variable [CharZero K] {s L : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b y v : Fin s→K}

/-- A linear read of the exact chronological reciprocal remainder.
Taking a row that vanishes on the remaining coordinates pays this
read with no restriction on the earlier clocks or weights. -/
theorem raw_reciprocal_remainder_linear_read
    (ha : ∀ i j,i≤j→A i j=0) (size : L+1=s)
    (top : tap A b L v≠0) (F : (Fin s→K)→ₗ[K] K)
    (i k : ℕ) (ipos : 1 ≤ i) (budget : i+k+3=L)
    (pay : ∀ q ≤ k+2,tap A b q (rawDiagonalCommutator A y (η A v (i-1)))=0)
    (endZero : ∀ w,LateAt (i+4) w → F w=0)
    (commZero : F (rawDiagonalCommutator A y (η A v (i-1)))=0) :
    (rawPhysicalClock y (i-1)-rawPhysicalClock y i)*
      F (rawReciprocalThreeData A b v L i)=0 := by
  have late := raw_three_commutator_remainder_late ha size top i k ipos budget pay
  have eq := endZero _ late
  rw [map_sub,map_smul,smul_eq_mul,commZero,zero_sub,neg_eq_zero] at eq
  exact eq

theorem raw_reciprocal_read_expanded (F : (Fin s→K)→ₗ[K] K) (i : ℕ) :
    F (rawReciprocalThreeData A b v L i)=
      F (η A v i)-(topRatio A b v L)*F (η A v (i+1))+
       (reciprocalTwo A b v L)*F (η A v (i+2))+
       (reciprocalThree A b v L)*F (η A v (i+3)) := by
  simp only [rawReciprocalThreeData,map_add,map_sub,map_smul,smul_eq_mul]

#print axioms raw_penultimate_h_visible
#print axioms raw_reciprocal_remainder_linear_read

end
end RKResearch.Certified.Graded.ERK12.ProtectedPools
end
