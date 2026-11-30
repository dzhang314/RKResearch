module

public import Init

/-! Portable cleared integer mirrors for the actual star two-clock
symmetric ingress and rank-safe two-coefficient recovery. -/

@[expose] public section
namespace RKCert.Portable.SDIRK8StarCubicPairPencilCleared

theorem lostSixthCoefficientFixesPairProductCleared
    (d2 d1 d0 l1 s y : Int)
    (hsum : d2 * (s + y) + d1 = 0)
    (hcoef : 8 * (d2 * s * s + d1 * s + d0) - 9 * l1 = 0) :
    8 * (d2 * s * y) = 8 * d0 - 9 * l1 := by
  have hz : (d2 * (s + y) + d1) * s = 0 := by simp [hsum]
  rw [Int.add_mul, Int.mul_add, Int.add_mul] at hz
  have hex : d2 * y * s = d2 * s * y := by
    rw [Int.mul_assoc, Int.mul_comm y s, ← Int.mul_assoc]
  rw [hex] at hz
  have he : d2 * s * s + d1 * s + d0 = d0 - d2 * s * y := by omega
  rw [he, Int.mul_sub] at hcoef
  omega

theorem actualPairQuadraticCoefficientsCleared
    (d2 d1 d0 l1 s y : Int)
    (hsum : d2 * (s + y) + d1 = 0)
    (hcoef : 8 * (d2 * s * s + d1 * s + d0) - 9 * l1 = 0) :
    d1 = -(d2 * (s + y)) ∧ 8 * d0 - 9 * l1 = 8 * (d2 * (s * y)) := by
  constructor
  · omega
  · simpa only [Int.mul_assoc] using
      (lostSixthCoefficientFixesPairProductCleared d2 d1 d0 l1 s y hsum hcoef).symm

theorem twoCoefficientAdjugateCleared
    (v00 v01 v10 v11 n0 n1 y0 y1 : Int)
    (h0 : v00 * n0 + v01 * n1 = y0)
    (h1 : v10 * n0 + v11 * n1 = y1) :
    (v00 * v11 - v01 * v10) * n0 = y0 * v11 - y1 * v01 ∧
    (v00 * v11 - v01 * v10) * n1 = v00 * y1 - v10 * y0 := by
  rw [← h0, ← h1]
  constructor
  · simp only [Int.sub_mul, Int.add_mul, Int.mul_assoc]
    rw [Int.mul_comm n0 v11, Int.mul_comm n0 v01, Int.mul_comm n1 v11,
      Int.mul_comm n1 v01, ← Int.mul_assoc v01 v11 n1,
      ← Int.mul_assoc v11 v01 n1, Int.mul_comm v11 v01,
      ← Int.mul_assoc v10 v01 n0, Int.mul_comm v10 v01,
      Int.mul_assoc v01 v10 n0]
    omega
  · simp only [Int.sub_mul, Int.mul_add, Int.mul_assoc]
    rw [← Int.mul_assoc v00 v10 n0, Int.mul_comm v00 v10, Int.mul_assoc v10 v00 n0,
      ← Int.mul_assoc v10 v01 n1, Int.mul_comm v10 v01, Int.mul_assoc v01 v10 n1]
    omega

theorem centeredPairPinsDiagonalCleared
    (d2 d1 s y : Int) (hsum : d2 * (s + y) + d1 = 0)
    (hcenter : s + y = 4) : 4 * d2 + d1 = 0 := by
  rw [hcenter, Int.mul_comm d2 4] at hsum
  exact hsum

#print axioms lostSixthCoefficientFixesPairProductCleared
#print axioms actualPairQuadraticCoefficientsCleared
#print axioms twoCoefficientAdjugateCleared
#print axioms centeredPairPinsDiagonalCleared
end RKCert.Portable.SDIRK8StarCubicPairPencilCleared
