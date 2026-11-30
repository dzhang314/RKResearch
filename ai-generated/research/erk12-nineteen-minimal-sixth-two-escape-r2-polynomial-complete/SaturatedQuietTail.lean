module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.SaturatedQuietTail

theorem exactWordCosts : 3+2=5 ∧ 2+2=4 ∧ 2+2+1=5 ∧
    1+2+1=4 ∧ 4+1=5 ∧ 3+1=4 := by decide

theorem earliestQuietNeedsTwo (d a : Nat) (deg : d ≤ 4)
    (positiveHull : 7 < d + 2*a) : 2 ≤ a := by omega

theorem longTailBudget (m j k : Nat) (h₁ : 6 ≤ m)
    (h₂ : j ≤ m-6) (h₃ : k ≤ 3) :
    k+2 ≤ 5 ∧ j+(k+1) ≤ m-2 ∧ j+4 ≤ m-2 := by omega

theorem sixNodePaidWords (d j : Nat) (dpos : 0 < d)
    (guard : d+j ≤ 5) : d ≤ 5 ∧ d-1+j ≤ 4 := by omega

theorem lastSixIndex (m : Nat) (h : 6 ≤ m) :
    m-6 = (m-5)-1 ∧ m-(m-6)=6 := by omega

theorem factorialDiscrepancy (b t : Int) :
    5*(b*t^4)^2 - 4*(b*t^3)*(b*t^5) = b^2*t^8 := by
  grind

theorem correctedGeometricRead (q y m₃ m₄ m₅ : Int) :
    ((5-q)*m₅-y*m₄)*m₄ - ((4-q)*m₄-y*m₃)*m₅ =
      m₄*m₅-y*(m₄^2-m₃*m₅) := by
  grind

theorem nonzeroMarkStep (r y z : Int)
    (mark : z = -y*r) (hr : r ≠ 0) (hy : y ≠ 0) :
    z ≠ 0 := by
  intro hz
  have hp : (-y)*r = 0 := mark.symm.trans hz
  rcases Int.mul_eq_zero.mp hp with h | h
  · exact hy (by omega)
  · exact hr h

/-- A nonzero initial read propagates along every actual nonunit clock. -/
theorem propagateMarked (r y : Nat → Int) (a n : Nat)
    (first : r a ≠ 0)
    (step : ∀ k, a ≤ k → k < a+n → r (k+1) = -y k * r k ∧ y k ≠ 0) :
    ∀ l, a ≤ l → l ≤ a+n → r l ≠ 0 := by
  have fiber : ∀ j, j ≤ n → r (a+j) ≠ 0 := by
    intro j
    induction j with
    | zero => simpa using first
    | succ j ih =>
      intro hj
      obtain ⟨eq, ne⟩ := step (a+j) (by omega) (by omega)
      have h := nonzeroMarkStep _ _ _ eq (ih (by omega)) ne
      simpa [Nat.add_assoc] using h
  intro l hlo hhi
  have h := fiber (l-a) (by omega)
  have key : a+(l-a)=l := by omega
  rwa [key] at h

end RKCert.Research.ERK12.SaturatedQuietTail
