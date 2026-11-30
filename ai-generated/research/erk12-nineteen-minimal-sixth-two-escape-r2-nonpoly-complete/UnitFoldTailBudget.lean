module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.UnitFoldTailBudget

/-- The terminal is nonunit, so these are exactly the possible second-unit
    positions and their genuine earlier unit representatives. -/
theorem unitPositions (a j : Nat) (ha : 2 ≤ a) (haj : a < j) (hj : j ≤ 5) :
    (a = 2 ∧ (j = 3 ∨ j = 4 ∨ j = 5)) ∨
    (a = 3 ∧ (j = 4 ∨ j = 5)) ∨ (a = 4 ∧ j = 5) := by
  omega

theorem paidCosts :
    2+2=4 ∧ 1+1+2=4 ∧ 2+2=4 ∧ 1+2=3 ∧
      1+2+1=4 ∧ 1+4+6=11 ∧ 4+7=11 := by decide

theorem paidResidualDegree (d j : Nat) (hd : 0 < d) (h : d+j ≤ 4) :
    d ≤ 4 ∧ d-1+j ≤ 3 := by omega

theorem paidAdvanceDegree (j m : Nat) (h : m+j ≤ 2) :
    m+2 ≤ 4 ∧ m+1+j ≤ 3 := by omega

theorem errorOutsideThree (offset steps : Nat) (hs : offset ≤ 5)
    (shift : offset+steps ≤ 5) (h : 2 ≤ steps) : offset ≤ 3 := by
  omega

theorem pooledMomentSeparator (u v : Int)
    (h₁ : 3*u + 2*v = 0) (h₂ : 4*u + 3*v = 0) : u = 0 ∧ v = 0 := by
  omega

theorem unitLosesNominalPart (r p : Int) (d : Nat) (hd : 0 < d) :
    r * 0^d + p = p := by
  cases d with
  | zero => omega
  | succ d => simp [Int.pow_succ]

theorem geometryFactor (b t : Int) :
    48*(b*t^3)^2 - 36*(b*t^2)*(b*t^4) = 12*b^2*t^6 := by
  grind

/-- The two corrected advance reads with the first-use error absorbed into
    m₂ form this exact determinant identity. -/
theorem correctedTwoReads (q x m₂ m₃ m₄ : Int) :
    ((4-q)*m₄-x*m₃)*m₃ - ((3-q)*m₃-x*m₂)*m₄ =
      m₃*m₄ - x*(m₃^2-m₂*m₄) := by
  grind

/-- The exact homogeneous three-row repair can use the two earlier zero
    reads without assuming that the unmarked global advance is exact. -/
theorem strictThird (a b s₁ s₂ s₃ y : Int)
    (h₁ : s₁=0) (h₂ : s₂=0) (hy : y ≠ 0)
    (h : a*s₁+b*s₂=y*s₃) : s₃=0 := by
  subst s₁
  subst s₂
  simp at h
  exact (Int.mul_eq_zero.mp h.symm).resolve_left hy

end RKCert.Research.ERK12.UnitFoldTailBudget
