module

public import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace RKCert.ReviewedNative.SDIRK8ActualSilentEighthCubic

/-- The actual silent eighth receives no ordinary weight. After the paid
eighth-column head and terminal read, its true reverse mass equals this
literal tail expression rather than an ordinary reflected weight. -/
theorem reverseMass {R : Type*} [CommRing R] (b γ u c d x α : R)
    (hc : c=x-γ*u) :
    b*((c-d-2*γ)*α+(x-d-2*γ)*(-α)-(γ*u)*α) = -2*b*γ*u*α := by
  rw [hc]
  ring

/-- Combine the actual row-nine equation of M⁻¹e8 and the paid pure dual
read w A M⁻¹e8=0. No profile or numerator assumptions enter the cubic. -/
theorem fixedGap {R : Type*} [CommRing R] [NoZeroDivisors R]
    (γ u k c d x α z₈ z₉ : R)
    (hg : γ ≠ 0) (hu : u ≠ 0) (ha : α ≠ 0) (hz : z₈ ≠ 0)
    (hc : c=x-γ*u) (hk : k=1+2*u-u^2)
    (hd : 2*(d-x)=γ*k*(u-2))
    (hM : γ^2*z₉=(c-d-2*γ)*α*z₈)
    (hW : (k-1)*α*z₈+γ*u*z₉=0) :
    d=x-2*γ*u ∧ -2+u+4*u^2-u^3=0 := by
  have hf : (u*α*z₈)*(d-(x-2*γ*u))=0 := by
    rw [hk] at hW
    rw [hc] at hM
    linear_combination -γ*hW + u*hM
  have he := (mul_eq_zero.mp hf).resolve_left (mul_ne_zero (mul_ne_zero hu ha) hz)
  have hd' := sub_eq_zero.mp he
  refine ⟨hd', ?_⟩
  rw [hd',hk] at hd
  have hh : γ*(-2+u+4*u^2-u^3)=0 := by linear_combination -hd
  exact (mul_eq_zero.mp hh).resolve_left hg

/-- The real silent physical clock is then on the arithmetic progression,
but no ordinary weight is assigned to it when cancelling this endpoint read. -/
theorem terminalAmplitude {R : Type*} [CommRing R] [NoZeroDivisors R]
    (γ u k c d x h_c h_x : R) (hg : γ ≠ 0) (hu : u ≠ 0)
    (hc : c=x-γ*u) (hd : d=x-2*γ*u)
    (h : (x-d)*h_c=k*(c-d)*h_x) : 2*h_c=k*h_x := by
  rw [hc,hd] at h
  have hh : (γ*u)*(2*h_c-k*h_x)=0 := by linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (mul_ne_zero hg hu))

end RKCert.ReviewedNative.SDIRK8ActualSilentEighthCubic
