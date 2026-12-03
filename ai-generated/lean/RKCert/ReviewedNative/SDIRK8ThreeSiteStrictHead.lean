module

public import RKCert.ReviewedNative.SDIRK8ThreeTallSlide
public import RKCert.ReviewedNative.GradedPointLossSupport

@[expose] public section

/-! Width-independent, original-order consequence: one strict hop
of an accelerated head cannot be confined to the last three physical
height levels (and its signed opposite cannot stay on the first three).
No restriction to singleton heights is needed here. -/
namespace RKResearch.Certified.Graded.DepthEight.LostHead
open GradedPathHeight GradedPathHeight.Words ShiftedWords ShiftedWords.Mirror ShiftedProbes Accelerated
open scoped Matrix
variable {K : Type*} [Field K] [CharZero K] {s H : ℕ} {A : Matrix (Fin s) (Fin s) K}
variable {b : Fin s→K} {g : K}

theorem hopped_front_not_on_three (o : HasOrder 8 A b) (ng : g≠0)
    (D : Profile (edgeMatrix A g) b H) (t : K) {k : ℕ} (near : H<k+3) :
    ¬D.Col k (fw (edgeMatrix A g) 1 (high A g t)) := by
  intro lost
  rw [←act_hop] at lost
  have hop {j : ℕ} {v : Fin s→K} (h : D.Col j v) : D.Col (j+1) (act A (.hop g) v):=
    next_col h (p:=.hop g) rfl
  have endword (w : List (Letter K)) (cap : w.length≤4) {j : ℕ}
      (set : D.Col j (run A w (act A (.hop g) (high A g t)))) (sep : H<j) :
      Accelerated.oneRead g t (.hop g::w)=0:=by
    rw [←front_paid o _ _ _ (by simp only [List.length_cons];omega),read_run]
    exact separate_dot D set D.true_row sep
  exact no_four_last_words g t ng
    (endword [.hop g,.hop g,.hop g] (by change 3≤4;decide) (hop (hop (hop lost))) near)
    (endword [.hop g,.hop g,.hop g,.hop g] (by change 4≤4;decide) (hop (hop (hop (hop lost)))) (by omega))
    (endword [.hop g,.hop g,.hop g,.mark 0] (by change 4≤4;decide) (ordinary_mark_keeps D (hop (hop (hop lost))) 0) near)
    (endword [.mark 0,.hop g,.hop g,.hop g] (by change 4≤4;decide) (hop (hop (hop (ordinary_mark_keeps D lost 0)))) near)

theorem hopped_rear_not_on_three (o : HasOrder 8 A b) (ng : g≠0)
    (D : Profile (edgeMatrix A g) b H) (t : K) :
    ¬D.Row 2 (bw (edgeMatrix A g) 1 (low A b g t)) := by
  intro lost
  let N:=edgeMatrix A g
  let r:=low A b g t
  have popword (w : List (Letter K)) :
      r ⬝ᵥ run A (w++[.hop g]) 1=bw N 1 r ⬝ᵥ run A w 1:=by
    rw [←read_run,read_append_run,read_run]
    change r ⬝ᵥ act A (.hop g) (run A w 1)=_
    rw [act_hop,fw,bw,Matrix.dotProduct_mulVec]
  have hop {j : ℕ} {v : Fin s→K} (h : D.Col j v) : D.Col (j+1) (act A (.hop g) v):=
    next_col h (p:=.hop g) rfl
  have start:=D.all_col (1:Fin s→K)
  have endword (w : List (Letter K)) (cap : w.length≤4) {j : ℕ}
      (set : D.Col j (run A (reverse w) 1)) (sep : 2<j) :
      Accelerated.oneRead g t (.hop g::w)=0:=by
    rw [rear_paid o _ _ _ (by simp only [List.length_cons];omega)]
    change sign (.hop g::w)*(r ⬝ᵥ run A (reverse w++[.hop g]) 1)=0
    rw [popword,separate_dot D set lost sep,mul_zero]
  exact no_four_last_words g t ng
    (endword [.hop g,.hop g,.hop g] (by change 3≤4;decide) (hop (hop (hop start))) (by decide))
    (endword [.hop g,.hop g,.hop g,.hop g] (by change 4≤4;decide) (hop (hop (hop (hop start)))) (by decide))
    (endword [.hop g,.hop g,.hop g,.mark 0] (by change 4≤4;decide) (hop (hop (hop (ordinary_mark_keeps D start (1-0))))) (by decide))
    (endword [.mark 0,.hop g,.hop g,.hop g] (by change 4≤4;decide) (ordinary_mark_keeps D (hop (hop (hop start))) (1-0)) (by decide))

end RKResearch.Certified.Graded.DepthEight.LostHead
