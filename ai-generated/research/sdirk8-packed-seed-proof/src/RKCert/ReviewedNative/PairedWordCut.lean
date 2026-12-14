module

public import Init.Data.List.Basic
public import Init.Data.Option.Basic
import Init.Data.List.Nat.TakeDrop
import Init.Data.List.TakeDrop
import Lean.Elab.Tactic.Omega

public section

/-! Exact word comparisons from two bounded end packets and at most one
middle action. Only the scalar adjoint identities are assumed; neither
nondegeneracy nor a matrix representation is needed. -/
namespace RKResearch.Certified.PairedWordCut

variable {L : Type _} {U : Type _} {V : Type _} {U' : Type _} {V' : Type _} {R : Type _}

/-- Move a prefix off the right slot of a pairing. The opposite fold
directions record the reversal without building a reversed list. -/
theorem foldr_pull (step : L → V → V) (pull : U → L → U)
    (pair : U → V → R)
    (adjoint : ∀ u a v, pair u (step a v) = pair (pull u a) v)
    (w : List L) (u : U) (v : V) :
    pair u (w.foldr step v) = pair (w.foldl pull u) v := by
  induction w generalizing u with
  | nil => rfl
  | cons a w ih =>
    exact (adjoint u a (w.foldr step v)).trans (ih (pull u a))

/-- A word of length at most 2d+1 can be read with both ends of length at
most d and either no middle letter or one middle letter. -/
theorem read_eq_of_middle_slot
    (step : L → V → V) (pull : U → L → U) (pair : U → V → R)
    (step' : L → V' → V') (pull' : U' → L → U') (pair' : U' → V' → R)
    (adjoint : ∀ u a v, pair u (step a v) = pair (pull u a) v)
    (adjoint' : ∀ u a v, pair' u (step' a v) = pair' (pull' u a) v)
    (u : U) (v : V) (u' : U') (v' : V') (d : Nat)
    (small : ∀ (l r : List L) (m : Option L), l.length ≤ d → r.length ≤ d →
      pair (l.foldl pull u) (m.elim (r.foldr step v) (fun a => step a (r.foldr step v))) =
        pair' (l.foldl pull' u') (m.elim (r.foldr step' v') (fun a => step' a (r.foldr step' v'))))
    (w : List L) (budget : w.length ≤ 2*d+1) :
    pair u (w.foldr step v) = pair' u' (w.foldr step' v') := by
  let l := w.take d
  let r := w.drop d
  have hl : l.length ≤ d := List.length_take_le d w
  have hr : r.length ≤ d+1 := by
    change (w.drop d).length ≤ d+1
    rw [List.length_drop]
    omega
  have split : l++r = w := List.take_append_drop d w
  have center (s : List L) (hs : s.length ≤ d+1) :
      pair (l.foldl pull u) (s.foldr step v) = pair' (l.foldl pull' u') (s.foldr step' v') := by
    cases s with
    | nil => exact small l [] none hl (Nat.zero_le d)
    | cons a tail => exact small l tail (some a) hl (Nat.le_of_succ_le_succ hs)
  calc
    _ = pair u ((l++r).foldr step v) := congrArg (fun q => pair u (q.foldr step v)) split.symm
    _ = pair (l.foldl pull u) (r.foldr step v) := by
      simpa only [List.foldr_append] using foldr_pull step pull pair adjoint l u (r.foldr step v)
    _ = pair' (l.foldl pull' u') (r.foldr step' v') := center r hr
    _ = pair' u' ((l++r).foldr step' v') := by
      simpa only [List.foldr_append] using (foldr_pull step' pull' pair' adjoint' l u' (r.foldr step' v')).symm
    _ = _ := congrArg (fun q => pair' u' (q.foldr step' v')) split

end RKResearch.Certified.PairedWordCut
