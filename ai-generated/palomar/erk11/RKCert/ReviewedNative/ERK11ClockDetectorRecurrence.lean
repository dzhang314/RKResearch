module
public import RKCert.ReviewedNative.ERK11NativeClockDelay

@[expose] public section

/-! # Exact clock-detector recurrence from the native forward grades -/
namespace RKResearch.Certified.Graded.ERK11BudgetFive
open RKResearch ERK11PaidPrefix Reverse Module
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 16) (Fin 16) K} {b : Fin 16 → K}

abbrev gradeBand (A : Matrix (Fin 16) (Fin 16) K) (b : Fin 16→K) (j : ℕ) :=
  markedTreeSpace A b (5+j)

omit [CharZero K] in
lemma gradeBand_mono (A : Matrix (Fin 16) (Fin 16) K) (b : Fin 16→K) : Monotone (gradeBand A b) := by
  intro j k jk
  exact sup_le_sup (treeSpace_mono A (by omega)) le_rfl

/-- At consecutive rank-one increments, the predecessor is the part of
its successor whose actual diagonal advance still lies in the successor.
This is the exact primal form of the backward detector recurrence. -/
theorem gradeBand_predecessor
    (ha : ∀ i j,i≤j→A i j=0) (ho : HasOrder 11 A b) (j : ℕ) (pay : j<4)
    (nonstable : ¬(∀ v∈gradeBand A b (j+1),Ymap A v∈gradeBand A b (j+1))) :
    gradeBand A b j = gradeBand A b (j+1) ⊓ (gradeBand A b (j+1)).comap (Ymap A) := by
  let U := gradeBand A b j
  let V := gradeBand A b (j+1)
  let W := V ⊓ V.comap (Ymap A)
  have inc : U≤W := le_inf (gradeBand_mono A b (by omega))
    (fun _ h=>markedTreeSpace_Y ha (order_eleven_fin16_paid_frame ha ho).2.2.1 (5+j) _ h)
  have proper : W<V := by
    refine lt_of_le_of_ne inf_le_left ?_
    intro eq
    apply nonstable
    intro v hv
    change Ymap A v∈V
    have h : v∈W := eq.symm ▸ hv
    exact (Submodule.mem_inf.mp h).2
  have rU : finrank K U=11+terminalDebit A b+j := (native_clockBand_eq_grade ha ho j (by omega)).2
  have rV : finrank K V=11+terminalDebit A b+(j+1) :=
    (native_clockBand_eq_grade ha ho (j+1) (by omega)).2
  have rr := Submodule.finrank_lt_finrank_of_lt proper
  change U=W
  exact Submodule.eq_of_le_of_finrank_le inc (show finrank K W≤finrank K U from by omega)

omit [CharZero K] in
lemma clockMoment_step (ℓ y v : Fin 16→K) (r : ℕ) :
    clockMoment ℓ y (diag y v) r=clockMoment ℓ y v (r+1) := by
  simp only [clockMoment,row_apply,dotProduct,diag_apply,pow_succ]
  apply Finset.sum_congr rfl
  intro i _
  ring

omit [CharZero K] in
lemma clockMoment_zero (ℓ y v : Fin 16→K) : clockMoment ℓ y v 0=row ℓ v := by
  simp only [clockMoment,pow_zero,one_mul]

set_option maxHeartbeats 1500000 in
/-- A terminal rank-two or rank-one clock detector generates the whole
paid flag of literal moment constraints by the same exact recurrence.
The localized row may be zero in the single-detector branches. -/
theorem clock_detector_recurrence
    (ha : ∀ i j,i≤j→A i j=0) (ho : HasOrder 11 A b) (L : ℕ) (lo : 1≤L) (hi : L≤5)
    (ℓ ℓ₀ : Fin 16→K) (θ : K)
    (localize : ∀ v,row ℓ₀ (Ymap A v)=θ*row ℓ₀ v)
    (nonstable : ∀ j,L-1=j → ¬(∀ v∈gradeBand A b j,Ymap A v∈gradeBand A b j))
    (base : ∀ v,v∈gradeBand A b (L-1) ↔ row ℓ₀ v=0 ∧ row ℓ v=0) :
    ∀ j,j<L → ∀ v,v∈gradeBand A b j ↔
      row ℓ₀ v=0 ∧ ∀ r,r<L-j → clockMoment ℓ (reflectedClock A) v r=0 := by
  have out : ∀ t,t<L → ∀ v,v∈gradeBand A b (L-1-t) ↔
      row ℓ₀ v=0 ∧ ∀ r,r<L-(L-1-t) → clockMoment ℓ (reflectedClock A) v r=0 := by
    intro t
    induction t with
    | zero =>
      intro _ v
      simp only [Nat.sub_zero]
      rw [base]
      constructor
      · rintro ⟨h,z⟩
        refine ⟨h,fun r lr=>?_⟩
        have r0 : r=0 := by omega
        rwa [r0,clockMoment_zero]
      · rintro ⟨h,z⟩
        exact ⟨h,(clockMoment_zero ℓ (reflectedClock A) v).symm ▸ z 0 (by omega)⟩
    | succ t ih =>
      intro tl v
      let j := L-1-(t+1)
      have jdef : j+1=L-1-t := by dsimp [j];omega
      have jcap : j<4 := by dsimp [j];omega
      have st : ¬(∀ v∈gradeBand A b (j+1),Ymap A v∈gradeBand A b (j+1)) := by
        by_cases u : L-1=j+1
        · exact nonstable (j+1) u
        · exact clockBand_has_not_stalled ha ho (j+1) (by omega)
      have dj (w : Fin 16→K) := ih (by omega) w
      rw [←jdef] at dj
      change v∈gradeBand A b j ↔ _
      rw [gradeBand_predecessor ha ho j jcap st,Submodule.mem_inf]
      change v∈gradeBand A b (j+1) ∧ Ymap A v∈gradeBand A b (j+1) ↔ _
      rw [dj,dj,localize]
      constructor
      · rintro ⟨⟨h,h0⟩,h1,h2⟩
        refine ⟨h,fun r hr=>?_⟩
        by_cases small : r<L-(j+1)
        · exact h0 r small
        · have er : r=(r-1)+1 := by omega
          have z := h2 (r-1) (by omega)
          rwa [clockMoment_step,←er] at z
      · rintro ⟨h,z⟩
        refine ⟨⟨h,fun r hr=>z r (by omega)⟩,?_,?_⟩
        · rw [h,mul_zero]
        · intro r hr
          rw [clockMoment_step]
          exact z (r+1) (by omega)
  intro j jl v
  have a := out (L-1-j) (by omega) v
  rwa [show L-1-(L-1-j)=j by omega] at a

end
end RKResearch.Certified.Graded.ERK11BudgetFive
