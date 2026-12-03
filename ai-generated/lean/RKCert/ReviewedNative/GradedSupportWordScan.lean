module

public import RKCert.ReviewedNative.GradedShiftedMiddleSlotAdvance

@[expose] public section
namespace RKResearch.Certified.Graded.ShiftedProbes
open ShiftedWords GradedPathHeight
open scoped Matrix
variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K]
variable {A : Matrix I I K} {b : I→K} {g : K} {H : ℕ}

def Slots (D : Profile (edgeMatrix A g) b H) : ℕ→List (Letter K)→Prop
  | _,[]=>True
  | k,p::w=>Allowed D k p ∧ Slots D (k+1) w

theorem advance_scan (D : Profile (edgeMatrix A g) b H) {k : ℕ} {x : I→K}
    (w : List (Letter K)) (ok : Slots D k w) (hx : D.Col k x) :
    D.Col (k+w.length) (run A w x) := by
  induction w generalizing k x with
  | nil=>exact hx
  | cons p w ih=>
    have step:=ih ok.2 (next_col hx ok.1)
    change D.Col (k+(w.length+1)) (run A w (act A p x))
    simpa only [Nat.add_right_comm k 1 w.length,Nat.add_assoc] using step

theorem separate_dot {k r : ℕ} (D : Profile (edgeMatrix A g) b H) {x y : I→K}
    (hx : D.Col k x) (hy : D.Row r y) (sep : r<k) : y ⬝ᵥ x=0 := by
  apply Finset.sum_eq_zero
  intro i _
  by_contra nz
  obtain ⟨ay,low⟩:=hy i (left_ne_zero_of_mul nz)
  exact (Nat.not_lt_of_ge (le_trans (hx i ay (right_ne_zero_of_mul nz)) low)) sep

omit [DecidableEq I] in
theorem read_run (A : Matrix I I K) (b : I→K) (w : List (Letter K)) (x : I→K) :
    reading A b w x=b ⬝ᵥ run A w x := by
  induction w generalizing x with
  | nil=>rfl
  | cons p w ih=>exact ih (act A p x)

end RKResearch.Certified.Graded.ShiftedProbes
