module

public import Init

@[expose] public section

namespace ERKAlignedAdjoint
open Lean.Grind
universe u

/-- A geometric sequence cannot agree to length three with affine times geometric,
unless its first geometric factor or the clock difference vanishes.
A pure identity over an arbitrary commutative ring. -/
theorem finiteDifference {K : Type u} [CommRing K] (m y z U V : K)
    (h₀ : m*y = U) (h₁ : m*y^2 = z*(U+V)) (h₂ : m*y^3 = z^2*(U+V+V)) :
    m*y*(y-z)^2 = 0 := by
  grind

/-- Scalar endgame after actual adjoint exactness and strictness supply the
three equations. No order or sign hypothesis is needed on the coefficient field. -/
theorem penultimate {K : Type u} [CommRing K]
    (domain : ∀ x a : K, x*a=0 → x=0 ∨ a=0)
    (m n y z k t a : K) (hm : m≠0) (hn : n≠0) (hyz : y-z≠0)
    (h₀ : m*y = n*(z*t+(k+1)*a))
    (h₁ : m*y^2 = n*z*(z*t+(k+2)*a))
    (h₂ : m*y^3 = n*z^2*(z*t+(k+3)*a)) :
    y=0 ∧ z≠0 ∧ t=0 ∧ a=0 := by
  let U := n*(z*t+(k+1)*a)
  let V := n*a
  have hz₀ : m*y=U := h₀
  have hz₁ : m*y^2=z*(U+V) := by dsimp [U,V]; grind
  have hz₂ : m*y^3=z^2*(U+V+V) := by dsimp [U,V]; grind
  have hp := finiteDifference m y z U V hz₀ hz₁ hz₂
  have cancel {x b : K} (hx : x≠0) (e : x*b=0) : b=0 := (domain x b e).resolve_left hx
  have hsq : (y-z)^2≠0 := by
    intro h
    have hh : (y-z)*(y-z)=0 := by grind
    exact hyz (cancel hyz hh)
  have hh : (y-z)^2*(m*y)=0 := by grind
  have hy := cancel hm (cancel hsq hh)
  have hz : z≠0 := by intro e; apply hyz; grind
  have hleft₀ : n*(z*t+(k+1)*a)=0 := by grind
  have e₀ := cancel hn hleft₀
  have hleft₁ : n*(z*(z*t+(k+2)*a))=0 := by grind
  have e₁ := cancel hz (cancel hn hleft₁)
  have ha : a=0 := by grind
  have ht : z*t=0 := by grind
  exact ⟨hy,hz,cancel hz ht,ha⟩

#print axioms finiteDifference
#print axioms penultimate
end ERKAlignedAdjoint
