module

public import RKCert.ReverseTwoNodeScalars
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! # A repeat exception for the four low two-node adjoint equations -/
namespace RKCert.ReverseTwoNode

variable {K : Type*} [Field K] [CharZero K]

/-- At the second previously opened clock, no shifted adjoint is
needed if its clock is not double the first, or if both the current
merged head and its actual advance have zero reads. -/
theorem two_node_repeat_without_shift {t u h g T S : K}
    (ht : t≠0) (hu : u≠0) (hut : u≠t) (hd : 3*t-2*u≠0)
    (h1 : T+S=u*h/2+2*g)
    (h2 : t*T+u*S=u^2*h/3+(4*t/3)*g)
    (h4 : gain t t*T+gain t u*S=slope t u*(u-t)*g)
    (guard : u≠2*t ∨ (h=0 ∧ g=0)) : S=0 := by
  rcases guard with anti|⟨w0,g0⟩
  · have hd₁ : t*3-u*2≠0 := by intro z; apply hd; linear_combination z
    have hd₂ : -(u*2)+t*3≠0 := by intro z; apply hd; linear_combination z
    have T' : T=u*h/2+2*g-S := by linear_combination h1
    have g' : g=gain t u*h-3*(u-t)*S/(2*t) := by
      unfold gain
      linear_combination (norm := (field_simp [ht]; ring)) (3/(2*t))*h2-(3/2)*h1
    rw [T',g'] at h4
    unfold gain slope at h4
    have e : (u-t)*u*(2*t-u)*S=0 := by
      linear_combination (norm := (ring_nf; field_simp [ht,hd,hd₁,hd₂]; ring))
        (t*(3*t-2*u))*h4
    exact (mul_eq_zero.mp e).resolve_left
      (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hut) hu) (sub_ne_zero.mpr anti.symm))
  · rw [w0,g0] at h1 h2
    have e : (u-t)*S=0 := by linear_combination h2-t*h1
    exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr hut)

/-- Without the shifted equation the original two-node step survives
at all receivers which do not carry a genuine non-silent doubled repeat. -/
theorem two_node_step_with_repeat_guard {t u x h g T S : K}
    (ht : t≠0) (hu : u≠0) (hut : u≠t) (hd : 3*t-2*u≠0)
    (h1 : T+S=x*h/2+2*g)
    (h2 : t*T+u*S=x^2*h/3+(4*t/3)*g)
    (h3 : t^2*T+u^2*S=x^3*h/4+(t^2+slope t u*(u-t)*(x-t))*g)
    (h4 : gain t t*T+gain t u*S=slope t u*(x-t)*g)
    (guard : x=u → u≠2*t ∨ (h=0 ∧ g=0)) :
    g=gain t x*h ∧ x*(x-t)*(x-u)*h=0 := by
  apply two_node_step ht hu hut hd h1 h2 h3 h4
  intro repeatClock
  have quiet := guard repeatClock
  subst x
  have e := two_node_repeat_without_shift ht hu hut hd h1 h2 h4 quiet
  rw [e,mul_zero]

#print axioms two_node_repeat_without_shift
#print axioms two_node_step_with_repeat_guard

end RKCert.ReverseTwoNode
end
