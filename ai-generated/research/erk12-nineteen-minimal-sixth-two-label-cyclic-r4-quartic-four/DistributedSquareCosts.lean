module

public import Init

@[expose] public section

namespace RKResearch.ERK12.DistributedSquareCosts

theorem every_square_mark_splits (j : Nat) (hj : j ≤ 5) :
    ∃ i j₁ j₂ : Nat, i ≤ 1 ∧ j₁ ≤ 2 ∧ j₂ ≤ 2 ∧ j = i+j₁+j₂ := by
  have h : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
  rcases h with h | h | h | h | h | h
  · subst j; exact ⟨0,0,0,by decide,by decide,by decide,by decide⟩
  · subst j; exact ⟨1,0,0,by decide,by decide,by decide,by decide⟩
  · subst j; exact ⟨0,2,0,by decide,by decide,by decide,by decide⟩
  · subst j; exact ⟨1,2,0,by decide,by decide,by decide,by decide⟩
  · subst j; exact ⟨0,2,2,by decide,by decide,by decide,by decide⟩
  · subst j; exact ⟨1,2,2,by decide,by decide,by decide,by decide⟩

theorem actual_square_caps :
    3+4+4=11 ∧ 2+5=7 ∧ 2+3=5 ∧ 17-11=6 ∧
    5+3-6=2 ∧ 4+2<9 ∧ 2+4<9 ∧ 1+7<9 ∧ 3+5<9 ∧ 2+5<8 := by decide

end RKResearch.ERK12.DistributedSquareCosts
