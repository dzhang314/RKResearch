module

public import RKReverseTwoNodeRepeatGuard
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Affine companion agreement is enough at a doubled physical repeat -/
namespace RKCert.ReverseTwoNode

variable {K : Type*} [Field K] [CharZero K]

/-- The exceptional doubled repeat need not have silent head and
companion. If its actual companion already equals the paid calibrated
multiple of the head, the first two scalar rows give zero incoming
later-clock tap. No shifted adjoint row is used. -/
theorem two_node_repeat_of_paid_companion_ratio {t u h g T S : K}
    (ht : t≠0) (hut : u≠t)
    (h1 : T+S=u*h/2+2*g)
    (h2 : t*T+u*S=u^2*h/3+(4*t/3)*g)
    (agree : g=gain t u*h) : S=0 := by
  rw [agree] at h1 h2
  unfold gain at h1 h2
  have e : (u-t)*S=0 := by
    linear_combination (norm := (field_simp [ht]; ring)) h2-t*h1
  exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr hut)

/-- Four paid scalar rows propagate two-site confinement when every
doubled repeat has the actual calibrated head/companion ratio. -/
theorem two_node_step_of_paid_repeat_ratio {t u x h g T S : K}
    (ht : t≠0) (hu : u≠0) (hut : u≠t) (hd : 3*t-2*u≠0)
    (h1 : T+S=x*h/2+2*g)
    (h2 : t*T+u*S=x^2*h/3+(4*t/3)*g)
    (h3 : t^2*T+u^2*S=x^3*h/4+(t^2+slope t u*(u-t)*(x-t))*g)
    (h4 : gain t t*T+gain t u*S=slope t u*(x-t)*g)
    (guard : x=u → u≠2*t ∨ g=gain t x*h) :
    g=gain t x*h ∧ x*(x-t)*(x-u)*h=0 := by
  apply two_node_step ht hu hut hd h1 h2 h3 h4
  intro repeatClock
  obtain noDouble|ratio := guard repeatClock
  · subst x
    rw [two_node_repeat_without_shift ht hu hut hd h1 h2 h4 (Or.inl noDouble),mul_zero]
  · subst x
    rw [two_node_repeat_of_paid_companion_ratio ht hut h1 h2 ratio,mul_zero]

#print axioms two_node_repeat_of_paid_companion_ratio
#print axioms two_node_step_of_paid_repeat_ratio

end RKCert.ReverseTwoNode
end
