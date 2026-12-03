module

public import RKCert.ReviewedNative.GradedCutSchedules
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ShiftedWords.Ranged
open GradedPathHeight GradedPathHeight.Decorations
open scoped Matrix
variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K]
variable {N : Matrix I I K} {b : I→K} {H : ℕ} (D : Profile N b H) (c : I→K)

omit [Fintype I] [DecidableEq I] [Field K] in
theorem split_slots {e t : List (ℕ×K)} {s k h : ℕ} (sk : s≤k) (kh : k≤h)
    (early : ∀q∈e,q.1<k) (late : ∀q∈t,k<q.1) :
    word (markslots e t) s (h-s)=word (lookup e) s (k-s)++word (fun i=>lookup t (i+1)) k (h-k) := by
  calc
    _=word (markslots e t) s ((k-s)+(h-k)):=congrArg _ (by omega)
    _=word (markslots e t) s (k-s)++word (markslots e t) k (h-k):=by
      simpa only [show s+(k-s)=k by omega] using word_split (markslots e t) s (k-s) (h-k)
    _=_:=by
      congr 1
      · apply word_congr
        intro i _ hi
        have z:=lookup_none t (i+1) (fun q mem=>by have :=late q mem;omega)
        simp only [markslots,z,Option.or_none]
      · apply word_congr
        intro i lo _
        have z:=lookup_none e i (fun q mem=>by have :=early q mem;omega)
        simp only [markslots,z,Option.none_or]

def readOn (u v : I→K) (ws : List (Option K)) := u ⬝ᵥ column N c ws v

def polar (R : List (Option K)→K) (s h : ℕ) (e t : List (ℕ×K)) :=
  R (word (markslots [] []) s (h-s))*R (word (markslots e t) s (h-s))-
  R (word (markslots e []) s (h-s))*R (word (markslots [] t) s (h-s))

theorem singleton_window {s k h : ℕ} {i : I} {u v : I→K} (one : D.Alone k i)
    (sk : s≤k) (kh : k≤h) (front : D.Col s v) (back : D.Row h u)
    (e t : List (ℕ×K)) (he : Honest D c e) (ht : Honest D c t)
    (early : ∀q∈e,q.1<k) (late : ∀q∈t,k<q.1) :
    readOn (N:=N) c u v (word (markslots e t) s (h-s))=
      covector N c (word (fun j=>lookup t (j+1)) k (h-k)) u i *
      column N c (word (lookup e) s (k-s)) v i := by
  rw [readOn,split_slots sk kh early late,column_append,adjunction]
  apply D.singleton_dot one
  · apply row_scan D c _ (scan_matches D _ _ k (h-k) 1 (fun j _ _=>matches_lookup D _ t ht (j+1)))
    simpa only [word_length,show k+(h-k)=h by omega] using back
  · have z:=col_scan D c _ (scan_matches D _ _ s (k-s) 0 (fun j _ _=>matches_lookup D _ e he j)) front
    simpa only [word_length,show s+(k-s)=k by omega] using z

/-- The endpoints can be genuine localized stage features, not just
the unweighted input and the original entire output row. -/
theorem covariance {s k h : ℕ} {i : I} {u v : I→K} (one : D.Alone k i)
    (sk : s≤k) (kh : k≤h) (front : D.Col s v) (back : D.Row h u)
    (e t : List (ℕ×K)) (he : Honest D c e) (ht : Honest D c t)
    (early : ∀q∈e,q.1<k) (late : ∀q∈t,k<q.1) :
    polar (readOn (N:=N) c u v) s h e t=0 := by
  have honest : Honest D c []:=by simp [Honest]
  have before : ∀q∈([]:List (ℕ×K)),q.1<k:=by simp
  have afterK : ∀q∈([]:List (ℕ×K)),k<q.1:=by simp
  have f:=singleton_window D c one sk kh front back
  rw [polar,f [] [] honest honest before afterK,f e t he ht early late,
    f e [] he honest early afterK,f [] t honest ht before late]
  ring

end RKResearch.Certified.Graded.ShiftedWords.Ranged
