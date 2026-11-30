module

public import Mathlib.Tactic.Ring.Basic

/-! Scalar identities for the literal all-singleton opening in the eight-clock F=0 chart. -/

@[expose] public section
namespace RKCert.Research.SDIRKEightAllDirtyEightClockFZeroSSS

theorem affine_pair_elimination {R : Type*} [CommRing R]
    (a₀ a₁ b₀ b₁ x : R) (ha : a₀ + a₁*x = 0) (hb : b₀ + b₁*x = 0) :
    a₀*b₁ - a₁*b₀ = 0 := by
  calc
    a₀*b₁ - a₁*b₀ = b₁*(a₀+a₁*x)-a₁*(b₀+b₁*x) := by ring1
    _ = _ := by rw [ha,hb]; ring1

theorem fourth_double_elimination {R : Type*} [CommRing R]
    (L A T B alpha beta g : R) (h : alpha*g = beta)
    (hU : L-(A-B*T)*g-B*g^2 = 0) :
    L*alpha^2-A*alpha*beta+B*(T*alpha*beta-beta^2) = 0 := by
  calc
    L*alpha^2-A*alpha*beta+B*(T*alpha*beta-beta^2) =
       alpha^2*(L-(A-B*T)*g-B*g^2) := by rw [← h]; ring1
    _ = _ := by rw [hU,mul_zero]

theorem trace_double_cancellation {R : Type*} [CommRing R]
    (z A B L : R) :
    z*(A^2+B*L)+A*B-z^3*L^2 = -(L*z^2-A*z-B)*(L*z+A) := by ring1

end RKCert.Research.SDIRKEightAllDirtyEightClockFZeroSSS
