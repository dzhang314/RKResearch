module

public import RKCert.ReviewedNative.SDIRK8FiveCutRows

@[expose] public section
/-! Rank-one cuts and clock marks have different hypotheses.  This
adapter lets a multiply occupied monochromatic level participate as a
mark, never as an implicitly one-dimensional interface. -/
namespace RKResearch.Certified.Graded.ShiftedWords
open RKResearch GradedPathHeight GradedPathHeight.Decorations

variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K] [CharZero K]

omit [Fintype I] [DecidableEq I] [CharZero K] in
theorem add_marked {N : Matrix I I K} {b : I→K} {H r : ℕ} {D : Profile N b H}
    {c : I→K} {x : K} {xs : List (ℕ×K)}
    (mono : ∀ i,D.active i → D.level i=r → c i=x) (others : Honest D c xs) :
    Honest D c ((r,x)::xs) := by
  intro z mem
  rcases List.mem_cons.mp mem with eq|tail
  · subst z;exact mono
  · exact others z tail

/-- Each rank cut has a real stage witness. Its position may differ
from all four mark heights; different marks may have equal clock values. -/
theorem five_rows_at_marked {A : Matrix I I K} {b : I→K} (ho : HasOrder 8 A b) (g : K)
    (D : Profile (edgeMatrix A g) b 7) (clock : ℕ→K) {a k l d s t : ℕ} {i j : I}
    (sl : s<l) (st1 : a<s) (st2 : k<t) (td : t<d) (ak : a<k) (ld : l<d)
    (cut1 : D.Alone s i) (cut2 : D.Alone t j)
    (marks : ∀ r∈[a,k,l,d],∀ v,D.active v → D.level v=r → nodes A v=clock r) :
    FiveCuts g a k l d (clock a) (clock k) (clock l) (clock d) := by
  have nil : Honest D (nodes A) [] := by simp [Honest]
  have ha:=add_marked (marks a (by simp)) nil
  have hk:=add_marked (marks k (by simp)) nil
  have hl:=add_marked (marks l (by simp)) nil
  have hd:=add_marked (marks d (by simp)) nil
  have hak:=add_marked (marks a (by simp)) hk
  have hld:=add_marked (marks l (by simp)) hd
  have sd : s<d := by omega
  have atime : a<t := by omega
  constructor
  · exact scheduled_covariance_zero ho g D (by decide) cut1 _ _ ha hl (by simpa using st1) (by simpa using sl)
  · exact scheduled_covariance_zero ho g D (by decide) cut1 _ _ ha hd (by simpa using st1) (by simpa using sd)
  · exact scheduled_covariance_zero ho g D (by decide) cut2 _ _ hk hd (by simpa using st2) (by simpa using td)
  · exact scheduled_covariance_zero ho g D (by decide) cut1 _ _ ha hld (by simpa using st1)
      (by simpa using And.intro sl sd)
  · exact scheduled_covariance_zero ho g D (by decide) cut2 _ _ hak hd (by simpa using And.intro atime st2)
      (by simpa using td)

end RKResearch.Certified.Graded.ShiftedWords
