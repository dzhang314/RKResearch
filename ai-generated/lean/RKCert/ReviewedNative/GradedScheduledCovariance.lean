module

public import RKCert.ReviewedNative.GradedCutSchedules
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace RKResearch.Certified.Graded.ShiftedWords
open RKResearch GradedPathHeight GradedPathHeight.Decorations
variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K] [CharZero K]

/-- Ordinary order pays each complete covariance, at arbitrary height.
The input marks are scheduled at level r, output marks at level t−1;
the theorem is unchanged if a clock time agrees across distinct levels. -/
theorem scheduled_covariance_zero {A : Matrix I I K} {b : I→K} {p H k : ℕ}
    (ho : HasOrder p A b) (g : K) (D : Profile (edgeMatrix A g) b H) (paid : H+1≤p)
    {i : I} (single : D.Alone k i) (early late : List (ℕ×K))
    (he : Honest D (nodes A) early) (hl : Honest D (nodes A) late)
    (se : ∀ q∈early,q.1<k) (sl : ∀ q∈late,k<q.1) :
    covariance H g early late=0 := by
  have up : k≤H := by rw [← single.2.1];exact D.bound i single.1
  let E (e : List (ℕ×K)) := word (lookup e) 0 k
  let T (t : List (ℕ×K)) := word (fun j=>lookup t (j+1)) k (H-k)
  have split (e t : List (ℕ×K)) (a : ∀ q∈e,q.1<k) (f : ∀ q∈t,k<q.1) :
      scaleRead H g e t=(40320:K)*co g (E e) (T t) := by
    unfold scaleRead co
    rw [read_split up a f]
  have a0 : ∀ q∈([]:List (ℕ×K)),q.1<k := by simp
  have t0 : ∀ q∈([]:List (ℕ×K)),k<q.1 := by simp
  have empty : Honest D (nodes A) [] := by simp [Honest]
  have al (e : List (ℕ×K)) : (E e).length=k := word_length _ _ _
  have tl (t : List (ℕ×K)) : k+(T t).length=H := by
    change k+(word _ k (H-k)).length=H
    rw [word_length];omega
  have atag (e : List (ℕ×K)) (hon : Honest D (nodes A) e) : Aligned D (nodes A) 0 0 (E e) :=
    scan_matches D _ _ 0 k 0 (fun j _ _=>matches_lookup D _ e hon j)
  have ttag (t : List (ℕ×K)) (hon : Honest D (nodes A) t) : Aligned D (nodes A) 1 k (T t) :=
    scan_matches D _ _ k (H-k) 1 (fun j _ _=>matches_lookup D _ t hon (j+1))
  have det := scalar_cut_covariance ho g D paid single (E []) (E early) (T []) (T late)
    (al _) (al _) (tl _) (tl _) (atag _ empty) (atag _ he) (ttag _ empty) (ttag _ hl)
  rw [covariance,split _ _ a0 t0,split _ _ se sl,split _ _ se t0,split _ _ a0 sl]
  linear_combination (40320:K)^2*det

end RKResearch.Certified.Graded.ShiftedWords
