module
public import RKCert.ReviewedNative.ERK11NoShortClockClosure

@[expose] public section

/-! # Native exact clock-delay ranks at the sixteen-stage ERK11 midpoint -/
namespace RKResearch.Certified.Graded.ERK11BudgetFive
open RKResearch ERK11PaidPrefix Reverse Module
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 16) (Fin 16) K} {b : Fin 16 → K}

def clockBand (A : Matrix (Fin 16) (Fin 16) K) (b : Fin 16→K) : ℕ→Submodule K (Fin 16→K)
  | 0 => markedTreeSpace A b 5
  | j+1 => clockBand A b j ⊔ (clockBand A b j).map (Ymap A)

omit [CharZero K] in
lemma clockBand_step (A : Matrix (Fin 16) (Fin 16) K) (b : Fin 16→K) (j : ℕ) :
    clockBand A b j ≤ clockBand A b (j+1) := le_sup_left

omit [CharZero K] in
lemma clockBand_mono (A : Matrix (Fin 16) (Fin 16) K) (b : Fin 16→K) :
    Monotone (clockBand A b) := monotone_nat_of_le_succ (clockBand_step A b)

omit [CharZero K] in
private theorem markedTreeSpace_mono_local (A : Matrix (Fin 16) (Fin 16) K) (b : Fin 16→K)
    {j k : ℕ} (le : j≤k) : markedTreeSpace A b j≤markedTreeSpace A b k :=
  sup_le_sup (treeSpace_mono A le) le_rfl

lemma clockBand_into_grade (ha : ∀ i j,i≤j→A i j=0) (last : LastActive b (Fin.last 15)) :
    ∀ j,clockBand A b j≤markedTreeSpace A b (5+j) := by
  intro j
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    change clockBand A b j ⊔ (clockBand A b j).map (Ymap A) ≤ _
    apply sup_le (ih.trans (markedTreeSpace_mono_local A b (by omega)))
    rintro _ ⟨v,hv,rfl⟩
    exact markedTreeSpace_Y ha last (5+j) v (ih hv)

/-- The first four clock increments are exactly one. The space reached
at each increment is the entire actual marked rooted grade, not merely
an abstract clock orbit of the same nominal dimensions. -/
theorem native_clockBand_eq_grade (ha : ∀ i j,i≤j→A i j=0) (ho : HasOrder 11 A b) :
    ∀ j≤4,clockBand A b j=markedTreeSpace A b (5+j) ∧
      finrank K (markedTreeSpace A b (5+j))=11+terminalDebit A b+j := by
  have frame := order_eleven_fin16_paid_frame ha ho
  have last := frame.2.2.1
  have main (j : ℕ) : j≤4 → clockBand A b j=markedTreeSpace A b (5+j) ∧
      finrank K (markedTreeSpace A b (5+j))=11+terminalDebit A b+j := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro cap
      cases j with
      | zero =>
        refine ⟨rfl,?_⟩
        have h := rank_sup_terminalMark (A:=A) (b:=b) (treeSpace A 5)
          (fun z=>endpoint_coordinate_out ha ho (q:=5) (by decide) (Fin.last 15) last.live
            (last.node_eq_one ha z))
        rw [frame.2.1] at h
        exact h
      | succ j =>
        have phase := ih j (by omega) (by omega)
        have nonstable : ¬(∀ v∈clockBand A b j,Ymap A v∈clockBand A b j) := by
          intro stable
          apply native_no_short_invariant_closure ha ho j (by omega) _
            (clockBand_into_grade ha last j) stable
          intro v hv k hk
          have prev := (ih k (by omega) (by omega)).1
          apply clockBand_mono A b hk
          rw [prev]
          exact Submodule.mem_sup_left (pow_mem_tree 5 k hv)
        have growth : clockBand A b j < clockBand A b (j+1) := by
          refine lt_of_le_of_ne (clockBand_step A b j) ?_
          intro equ
          apply nonstable
          intro v hv
          rw [equ]
          exact Submodule.mem_sup_right (Submodule.mem_map_of_mem hv)
        have down := Submodule.finrank_lt_finrank_of_lt growth
        rw [phase.1,phase.2] at down
        let U := clockBand A b (j+1)
        let V := markedTreeSpace A b (5+(j+1))
        have up : finrank K V + (4-(j+1)) ≤ 15+terminalDebit A b :=
          marked_tree_backward_room ha ho last (5+(j+1)) (4-(j+1)) (by omega)
        have low : 11+terminalDebit A b+j < finrank K U := down
        have inc : U≤V := clockBand_into_grade ha last (j+1)
        have bound : finrank K U ≤ finrank K V := Submodule.finrank_mono inc
        clear down
        have rank : finrank K V=11+terminalDebit A b+(j+1) := by omega
        have eq : U=V := Submodule.eq_of_le_of_finrank_le inc (show finrank K V≤finrank K U from by omega)
        exact ⟨eq,rank⟩
  exact main

omit [CharZero K] in
lemma clockBand_has_not_stalled (ha : ∀ i j,i≤j→A i j=0) [CharZero K] (ho : HasOrder 11 A b)
    (j : ℕ) (cap : j<4) : ¬(∀ v∈markedTreeSpace A b (5+j),Ymap A v∈markedTreeSpace A b (5+j)) := by
  intro inv
  have a := native_clockBand_eq_grade ha ho j (by omega)
  have c := native_clockBand_eq_grade ha ho (j+1) (by omega)
  have e : clockBand A b (j+1) = clockBand A b j := by
    change clockBand A b j ⊔ (clockBand A b j).map (Ymap A) = _
    apply sup_eq_left.mpr
    rintro _ ⟨v,hv,rfl⟩
    rw [a.1] at hv ⊢
    exact inv v hv
  rw [a.1,c.1] at e
  have ee := congrArg (fun W : Submodule K (Fin 16→K)=>finrank K W) e
  rw [a.2,c.2] at ee
  omega

end
end RKResearch.Certified.Graded.ERK11BudgetFive
