module

public import RKCert.ReviewedNative.GradedPathHeightDecorations
public import RKCert.ReviewedNative.GradedShiftedWordPrograms

@[expose] public section

/-! For a tableau of ordinary order p, transport a true singleton cut to
its graded scalar model. Each program has exactly the physical number of
slots. This theorem neither divides by a tall moment nor assumes its
nonvanishing, and works for any cut height. -/
namespace RKResearch.Certified.Graded.ShiftedWords
open RKResearch GradedPathHeight GradedPathHeight.Decorations
open scoped Matrix
variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K]

def markCode (g : K) : Option K→Letter K
  | none => .hop g
  | some z => .mark z

theorem physical_code (A : Matrix I I K) (b : I→K) (g : K) (ws : List (Option K)) (x : I→K) :
    reading A b (ws.map (markCode g)) x=b ⬝ᵥ column (edgeMatrix A g) (nodes A) ws x := by
  induction ws generalizing x with
  | nil => rfl
  | cons o ws ih =>
    change reading A b (ws.map (markCode g)) (act A (markCode g o) x)=_
    rw [ih]
    cases o with
    | none => exact congrArg (fun y=>b ⬝ᵥ column (edgeMatrix A g) (nodes A) ws y) (act_hop A g x)
    | some z => exact congrArg (fun y=>b ⬝ᵥ column (edgeMatrix A g) (nodes A) ws y) (act_mark A z x)

def co (g : K) (a t : List (Option K)) : K := model ((a++t).map (markCode g)) 1

variable [CharZero K] {A : Matrix I I K} {b : I→K} {p H : ℕ}

theorem actual_co (h : HasOrder p A b) (g : K) (a t : List (Option K))
    (budget : 1+a.length+t.length≤p) :
    read (edgeMatrix A g) (nodes A) b (a++t)=co g a t := by
  have pay : 1+((a++t).map (markCode g)).length≤p := by
    simpa only [List.length_map,List.length_append,Nat.add_assoc] using budget
  exact (physical_code A b g (a++t) 1).symm.trans (reading_one h _ pay)

theorem scalar_cut_covariance (h : HasOrder p A b) (g : K) (D : Profile (edgeMatrix A g) b H)
    (paid : H+1≤p) {k : ℕ} {i : I} (single : D.Alone k i)
    (a a' t t' : List (Option K)) (al : a.length=k) (al' : a'.length=k)
    (tl : k+t.length=H) (tl' : k+t'.length=H)
    (ag : Aligned D (nodes A) 0 0 a) (ag' : Aligned D (nodes A) 0 0 a')
    (tg : Aligned D (nodes A) 1 k t) (tg' : Aligned D (nodes A) 1 k t') :
    co g a t*co g a' t'=co g a' t*co g a t' := by
  rw [← actual_co h g a t (by omega),← actual_co h g a' t' (by omega),
    ← actual_co h g a' t (by omega),← actual_co h g a t' (by omega)]
  exact cut_determinant D (nodes A) single a a' t t' al al' tl tl' ag ag' tg tg'

end RKResearch.Certified.Graded.ShiftedWords
