module

public import RKCert.ReviewedNative.GradedPathHeightWindows

@[expose] public section
/-! Move a single original vertex up by one when it has no edge into
the next level. All original taps, weights and active vertices are
unchanged; the new labels are a cover and need not be true heights. -/
namespace RKResearch.Certified.GradedPathHeight.Profile
variable {I R : Type*} [DecidableEq I] [Zero R] {N : Matrix I I R} {b : I→R} {H : ℕ}
variable (D : Profile N b H)

def raiseOne (i : I) (k : ℕ) (old : D.level i=k) (room : k+1≤H)
    (free : ∀ j,D.active j → N j i≠0 → D.level j≠k+1) : Profile N b H where
  active:=D.active
  level:=fun j=>if j=i then k+1 else D.level j
  bound:=by intro j aj;split <;> first | exact room | exact D.bound j aj
  output:=D.output
  raises:=by
    intro j a aj tap
    obtain ⟨aa,lt⟩:=D.raises j a aj tap
    refine ⟨aa,?_⟩
    by_cases eq : a=i
    · subst a
      have ne : j≠i:=fun e=>by rw [e] at lt;exact (lt_irrefl _ lt)
      rw [ite_eq_left rfl,ite_eq_right ne]
      have avoid:=free j aj tap
      omega
    · rw [ite_eq_right eq]
      by_cases jeq : j=i
      · subst j
        rw [ite_eq_left rfl]
        omega
      · simpa only [ite_eq_right jeq] using lt

theorem raised_lower {i : I} {k : ℕ} {old : D.level i=k} {room : k+1≤H}
    {free : ∀ j,D.active j → N j i≠0 → D.level j≠k+1} {r : ℕ} {x : I}
    (early : r<k) (alone : D.Alone r x) : (D.raiseOne i k old room free).Alone r x := by
  have nx : x≠i:=fun e=>by have a:=alone.2.1;rw [e,old] at a;omega
  refine ⟨alone.1,?_,?_⟩
  · simpa only [raiseOne,ite_eq_right nx] using alone.2.1
  · intro j act lev
    by_cases eq : j=i
    · subst j
      change (if i=i then k+1 else D.level i)=r at lev
      rw [ite_eq_left (rfl : i=i)] at lev
      omega
    · exact alone.2.2 j act (by simpa only [raiseOne,ite_eq_right eq] using lev)

theorem raised_remaining {i x : I} {k : ℕ} {old : D.level i=k} {room : k+1≤H}
    {free : ∀ j,D.active j → N j i≠0 → D.level j≠k+1}
    (dif : x≠i) (live : D.active x) (height : D.level x=k)
    (only : ∀ j,D.active j → D.level j=k → j=i ∨ j=x) :
    (D.raiseOne i k old room free).Alone k x := by
  refine ⟨live,?_,?_⟩
  · simpa only [raiseOne,ite_eq_right dif] using height
  · intro j act lev
    by_cases eq : j=i
    · subst j
      change (if i=i then k+1 else D.level i)=k at lev
      rw [ite_eq_left (rfl : i=i)] at lev
      omega
    · exact (only j act (by simpa only [raiseOne,ite_eq_right eq] using lev)).resolve_left eq

end RKResearch.Certified.GradedPathHeight.Profile
