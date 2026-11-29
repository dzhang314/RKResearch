module
public import RKCert.ReviewedNative.ERK11NativeNewtonFrame

@[expose] public section

/-! # Literal row support and invariant detector exhaustion -/
namespace RKResearch.Certified.Graded.ERK11BudgetFive
open RKResearch ERK11PaidPrefix Reverse WeightedNative
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 16) (Fin 16) K} {b u : Fin 16→K} {L : ℕ}
variable {ℓ ℓ₀ : Fin 16→K}

/-- Get the genuine Newton sequence and the actual positive late seed
for either of the distinct detector lengths. -/
theorem exists_native_newton_frame (ha : ∀ i j,i≤j→A i j=0) (ho : HasOrder 11 A b)
    (low : 4≤L) (high : L≤5) (chart : NativeClockChart A b L ℓ ℓ₀)
    (supp : ∀ i : Fin 16,10+L+1 ≤ i.val → ℓ i=0) :
    ∃ u, u∈treeSpace A 5 ∧ LateSix u ∧ (∃ q,1≤q ∧ q≤5 ∧ tap A b q u≠0) ∧
      (∀ j,ℓ (detectorIndex L high j)≠0) ∧ Nonempty (NativeNewtonFrame A b L ℓ ℓ₀ u) := by
  obtain ⟨dt,v,hv,late,live,parts⟩:=native_detector_fills_tail ha ho L (by omega) high ℓ ℓ₀ chart supp
  have d (j : Fin (L+1)) : ℓ (detectorIndex L high j)≠0 :=
    fun bad=>parts j (by rw [bad,zero_mul])
  have vs (j : Fin (L+1)) : v (detectorIndex L high j)≠0 :=
    fun bad=>parts j (by rw [bad,mul_zero])
  exact ⟨v,hv,late,live,d,⟨build_native_newton_frame ha low high chart dt supp d vs hv
    (lateAt_ten_of_lateSix late)⟩⟩

omit [CharZero K] in
lemma row_when_tail_is_zero (β v : Fin 16→K) (i : Fin 16)
    (early : LateAt i.val v) (later : ∀ j : Fin 16,i<j → β j=0) : row β v=β i*v i := by
  classical
  rw [row_apply,dotProduct,Finset.sum_eq_single i]
  · intro j _ ne
    by_cases a : j < i
    · rw [early j a,mul_zero]
    · rw [later j (lt_of_le_of_ne (le_of_not_gt a) (Ne.symm ne)),zero_mul]
  · intro no
    exact (no (Finset.mem_univ _)).elim

/-- An actual row annihilating all Newton vectors after the first has no
literal physical support after row eleven. The optional stage sixteen
is tested separately, never accidentally absorbed as a detector. -/
theorem row_zero_late_from_newton (N : NativeNewtonFrame A b L ℓ ℓ₀ u) (β : Fin 16→K)
    (endZero : L=4 → β (Fin.last 15)=0)
    (reads : ∀ j,1≤j → j≤L → row β (N.v j)=0) :
    ∀ i : Fin 16,11 ≤ i.val → β i=0 := by
  have down (d : ℕ) : ∀ i : Fin 16,i.val=15-d → 11 ≤ i.val → β i=0 := by
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro i ie il
      have hi := i.isLt
      by_cases outside : 10+L < i.val
      · have le := N.low
        have hL : L=4 := by omega
        have atEnd : i=Fin.last 15 := Fin.ext (by change i.val=15;omega)
        rw [atEnd]
        exact endZero hL
      · let j := i.val-10
        have jL : j≤L := by dsimp [j];omega
        have jPos : 1≤j := by dsimp [j];omega
        have expr : 10+j=i.val := by dsimp [j];omega
        have led : N.v j i≠0 := by
          have e : detectorIndex L N.high ⟨j,by omega⟩=i := Fin.ext expr
          simpa only [e] using N.leading j jL
        have prev (t : Fin 16) (before : i<t) : β t=0 := by
          have he : i.val < t.val := before
          have ht := t.isLt
          exact ih (15-t.val) (by omega) t (by omega) (by omega)
        have part : LateAt i.val (N.v j) := by rw [←expr];exact N.chronology j jL
        have m := reads j jPos jL
        rw [row_when_tail_is_zero β _ i part prev] at m
        exact (mul_eq_zero.mp m).resolve_right led
  intro i ii
  have h := i.isLt
  exact down (15-i.val) i (by omega) ii

lemma beta_tap_row_last_zero (ha : ∀ i j,i≤j→A i j=0) {m : ℕ} (mpos : 1≤m) :
    ((mat A.transpose^m) b) (Fin.last 15)=0 := by
  calc
    _ = row ((mat A.transpose^m) b) (endCoord K) := (row_coordinate _ _).symm
    _ = tap A b m (endCoord K) := row_tap_eq A b m _
    _ = 0 := endCoord_tap_zero ha mpos

/-- The true invariant terminal hyperplane cannot occur. Its extra
advance is the actual last coordinate, whose ordinary weight is live. -/
theorem native_invariant_detector_false
    (ha : ∀ i j,i≤j→A i j=0) (ho : HasOrder 11 A b)
    (chart : NativeClockChart A b 4 ℓ ℓ₀) (loLive : ℓ₀ (Fin.last 15)≠0)
    (lastZero : ℓ (Fin.last 15)=0) : False := by
  have supp (i : Fin 16) (fee : 10+4+1 ≤ i.val) : ℓ i=0 := by
    have e : i=Fin.last 15 := Fin.ext (by change i.val=15;have :=i.isLt;omega)
    rwa [e]
  obtain ⟨v,hv,late,live,_,⟨N⟩⟩:=exists_native_newton_frame ha ho (by decide) (by decide) chart supp
  have dom : ((4:ℕ)=5 ∨ ℓ₀ (Fin.last 15)≠0) ∨ 1≤0 := Or.inl (Or.inr loLive)
  have term : N.γ 0 (4+1)≠0 := by
    change tap A b 0 (N.v (4+1))≠0
    rw [N.after _ (by decide)]
    have live := (order_eleven_fin16_paid_frame ha ho).2.2.1.live
    change row b (endCoord K)≠0
    rwa [row_coordinate]
  have pen : chainRead N.a (N.γ 0) 4 0=0 := by
    rw [←N.read ha 0 dom,N.initial]
    exact native_fin16_penultimate_zero ha ho hv late
  have p : ∃ q,1≤q ∧ q≤4+1 ∧ chainRead N.a (N.γ 0) q 0≠0 := by
    obtain ⟨q,ql,qh,read⟩:=live
    refine ⟨q,ql,qh,?_⟩
    rwa [←N.read ha 0 dom,Nat.zero_add,N.initial]
  have lastPaid : physicalY A (10+4)*N.γ 0 4=N.a 4*N.γ 0 (4+1) := by
    have e := tap_one_reflected_clock ho (k:=0) (j:=5+4) (N.v 4)
      (N.paid hv (by decide)) (by decide)
    change tap A b 0 (Ymap A (N.v 4))=_ at e
    rw [N.endY hv loLive,map_smul,smul_eq_mul,show 0+1=0+1 from rfl,N.read ha 0 dom 1 4] at e
    simpa only [chainRead,Nat.zero_add,Nat.cast_one,one_mul] using e
  apply invariant_detector_chain_false (L:=4) (by decide) term N.distinct ?_ lastPaid pen p
  intro j k jl fee
  simpa only [Nat.zero_add] using N.clock_paid ha ho hv 0 dom j k jl (by omega)

end
end RKResearch.Certified.Graded.ERK11BudgetFive
