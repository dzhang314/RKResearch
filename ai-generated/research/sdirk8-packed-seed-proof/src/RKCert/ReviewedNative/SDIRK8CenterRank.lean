module

public import RKCert.ReviewedNative.SDIRK8CenterGaps
public import RKCert.ReviewedNative.SDIRK8EndLifts
import Mathlib.Tactic.Ring

public section

/-! The center scale follows from a defect-free scalar pivot. The
alignment removes the moving defect; no inverse of a lifted value or
new packed inverse is needed. -/
namespace RKResearch.Certified.SDIRK8WordPackets

variable {K : Type*} [Field K]

@[expose] def centerGap (z a : K) : Bool → Bool → K
  | false, false => gapFF z
  | true, true => gapGG z a
  | _, _ => gapFG z a

/-- Recover all three model entries from the determinant, the alignment
and the scalar scale test. The nonzero polynomial is paid by distinct
clocks in the actual application. -/
theorem center_outer [CharZero K] (A B C a m g ξ : K)
    (sep : 9*(m-a)*(m-1)*(m-4)*(m-7) ≠ 0)
    (hA : A ≠ 0) (det : A*C = B^2)
    (align : A*liftG a m g = B*liftF m g)
    (pivot : (5*A*(m-a)+B*((17/6)*m-9))^2 =
      ξ*A*(9*(m-a)*(m-1)*(m-4)*(m-7))^2) :
    let U := liftF m g
    let V := liftG a m g
    A = ξ*U*U ∧ B = ξ*U*V ∧ C = ξ*V*V := by
  let U := liftF m g
  let V := liftG a m g
  let D := 9*(m-a)*(m-1)*(m-4)*(m-7)
  let T := 5*A*(m-a)+B*((17/6)*m-9)
  change A*V = B*U at align
  change T^2 = ξ*A*D^2 at pivot
  have elim : T*U = A*D := by
    calc
      _ = 5*A*(m-a)*U + ((17/6)*m-9)*(B*U) := by unfold T; ring
      _ = _ := by
        rw [← align]
        dsimp only [U, V, liftF, liftG, D]
        ring
  have nz : T*U ≠ 0 := by rw [elim]; exact mul_ne_zero hA sep
  have ff : A = ξ*U*U := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (left_ne_zero_of_mul nz))
    calc
      _ = ξ*(A*D)^2 := by rw [pivot]; ring
      _ = ξ*(T*U)^2 := by rw [elim]
      _ = _ := by ring
  have fg : B = ξ*U*V := by
    apply mul_left_cancel₀ hA
    calc
      A*B = ξ*U*(B*U) := by rw [ff]; ring
      _ = ξ*U*(A*V) := by rw [align]
      _ = _ := by ring
  refine ⟨ff, fg, mul_left_cancel₀ hA ?_⟩
  calc
    A*C = B^2 := det
    _ = B*(ξ*U*V) := by rw [fg]; ring
    _ = ξ*V*(B*U) := by ring
    _ = _ := by rw [← align]; ring

end RKResearch.Certified.SDIRK8WordPackets
