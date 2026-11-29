module
public import RKCert.ReviewedNative.ERK11PaidPrefixDecoder
public import RKCert.ReviewedNative.ERK11BudgetFiveNativeLate
public import RKCert.ReviewedNative.ERK11BudgetFiveVisibleTap

@[expose] public section

/-! # Unrestricted reviewed entrance and the no-top branch at sixteen stages

This module supplies the exact native `HasOrder` adapters for the first
new steps of the mathematical seventeen-stage floor. It does not
assert the floor itself: the visible top branch and the later detector
exhaustion are still separate obligations.
-/
namespace RKResearch.Certified.Graded.ERK11BudgetFive
open RKResearch ERK11PaidPrefix
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- The budget-five penultimate read vanishes on every actual late
rooted vector in the kernel of the top read, without an extra hypothesis
on the literal last coefficient. -/
theorem native_fin16_no_top_penultimate
    {A : Matrix (Fin 16) (Fin 16) K} {b v : Fin 16 → K}
    (ha : ∀ i j,i≤j→A i j=0) (ho : HasOrder 11 A b)
    (hv : v∈treeSpace A 5) (late : LateSix v) (noTop : tap A b 5 v=0) : tap A b 4 v=0 :=
  native_fin16_penultimate_zero_of_top_zero ha ho
    (order_eleven_fin16_paid_frame ha ho).2.2.1.live hv late noTop

/-- In any literal sixteen-stage reviewed order-eleven tableau, a real
late rooted column reads nontrivially in the top tap or in one of the
first three positive taps. This does not presume either alternative. -/
theorem native_fin16_top_or_early_positive
    {A : Matrix (Fin 16) (Fin 16) K} {b : Fin 16 → K}
    (ha : ∀ i j,i≤j→A i j=0) (ho : HasOrder 11 A b) :
    (∃ v∈treeSpace A 5,LateSix v ∧ tap A b 5 v≠0) ∨
    (∃ v∈treeSpace A 5,LateSix v ∧ ∃ m : Fin 3,tap A b (m.val+1) v≠0) := by
  by_cases yes : ∃ v∈treeSpace A 5,LateSix v ∧ tap A b 5 v≠0
  · exact Or.inl yes
  · right
    obtain ⟨v,hv,late,m,live⟩ := order_eleven_live_positive_late_tap ha ho
    have noTop : tap A b 5 v=0 := by
      by_contra h
      exact yes ⟨v,hv,late,h⟩
    have noPen := native_fin16_no_top_penultimate ha ho hv late noTop
    have small : m.val<3 := by
      by_contra! large
      by_cases eq : m.val=3
      · exact live (by simpa only [eq] using noPen)
      · have eq4 : m.val=4 := by have := m.isLt; omega
        exact live (by simpa only [eq4] using noTop)
    exact ⟨v,hv,late,⟨m.val,small⟩,live⟩

end
end RKResearch.Certified.Graded.ERK11BudgetFive
