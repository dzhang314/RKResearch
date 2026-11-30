module

public import Init

@[expose] public section
namespace RKResearch.ERK12InvariantOneExceptional

open Lean

variable {R : Type u} [Grind.CommRing R]

set_option maxHeartbeats 0

private def det (x₀ y₀ z₀ x₁ y₁ z₁ x₂ y₂ z₂ : R) : R :=
  x₀*(y₁*z₂-z₁*y₂)-y₀*(x₁*z₂-z₁*x₂)+z₀*(x₁*y₂-y₁*x₂)

private theorem detDependency
    (x₀ y₀ z₀ x₁ y₁ z₁ x₂ y₂ z₂ a b : R)
    (h₀ : z₀ = a*x₀+b*y₀) (h₁ : z₁ = a*x₁+b*y₁)
    (h₂ : z₂ = a*x₂+b*y₂) :
    det x₀ y₀ z₀ x₁ y₁ z₁ x₂ y₂ z₂ = 0 := by
  rw [h₀,h₁,h₂]
  unfold det
  grind only

def firstResidue (a r : R) : R := -5*a^2+4*a*r+3*a-2*r
def nextResidue (a r : R) : R := -6*a^2+5*a*r+4*a-3*r

theorem twoMinorFactors (a r s t : R)
    (h₀ : r^2*(2*r-3*a) = s*(2-3*a)+t*(6*(1-a)))
    (h₁ : r^3*(3*r-4*a) = s*(3-4*a)+t*(12*(1-a)))
    (h₂ : r^4*(4*r-5*a) = s*(4-5*a)+t*(20*(1-a)))
    (h₃ : r^5*(5*r-6*a) = s*(5-6*a)+t*(30*(1-a))) :
    12*r^2*(a-1)*(r-1)^2*firstResidue a r = 0 ∧
      20*r^3*(a-1)*(r-1)^2*nextResidue a r = 0 := by
  constructor
  · calc
      _ = det (2-3*a) (6*(1-a)) (r^2*(2*r-3*a))
              (3-4*a) (12*(1-a)) (r^3*(3*r-4*a))
              (4-5*a) (20*(1-a)) (r^4*(4*r-5*a)) := by
        unfold det firstResidue
        grind only
      _ = 0 := detDependency _ _ _ _ _ _ _ _ _ _ _ h₀ h₁ h₂
  · calc
      _ = det (3-4*a) (12*(1-a)) (r^3*(3*r-4*a))
              (4-5*a) (20*(1-a)) (r^4*(4*r-5*a))
              (5-6*a) (30*(1-a)) (r^5*(5*r-6*a)) := by
        unfold det nextResidue
        grind only
      _ = 0 := detDependency _ _ _ _ _ _ _ _ _ _ _ h₁ h₂ h₃

theorem residueElimination (a r : R) :
    (5*a-3)*firstResidue a r-(4*a-2)*nextResidue a r = -a*(a-1)^2 := by
  unfold firstResidue nextResidue
  grind only

private theorem productNonzero (split : ∀ x y : R, x*y=0 → x=0 ∨ y=0)
    {x y : R} (hx : x≠0) (hy : y≠0) : x*y≠0 :=
  fun h => (split _ _ h).elim hx hy

private theorem squareNonzero (split : ∀ x y : R, x*y=0 → x=0 ∨ y=0)
    {x : R} (hx : x≠0) : x^2≠0 := by
  intro h
  apply productNonzero split hx hx
  calc
    x*x = x^2 := by grind only
    _ = 0 := h

private theorem cubeNonzero (split : ∀ x y : R, x*y=0 → x=0 ∨ y=0)
    {x : R} (hx : x≠0) : x^3≠0 := by
  intro h
  apply productNonzero split (squareNonzero split hx) hx
  calc
    x^2*x = x^3 := by grind only
    _ = 0 := h

private theorem negNonzero {x : R} (hx : x≠0) : -x≠0 := by
  intro h
  apply hx
  calc
    x = -(-x) := by grind only
    _ = 0 := by rw [h]; grind only

theorem noExceptionalReceiver (a r s t : R)
    (split : ∀ x y : R, x*y=0 → x=0 ∨ y=0)
    (h3 : (3:R) ≠ 0) (h12 : (12:R) ≠ 0) (h20 : (20:R) ≠ 0)
    (ha : a≠0) (hr : r≠0) (hre : r≠1)
    (h₀ : r^2*(2*r-3*a) = s*(2-3*a)+t*(6*(1-a)))
    (h₁ : r^3*(3*r-4*a) = s*(3-4*a)+t*(12*(1-a)))
    (h₂ : r^4*(4*r-5*a) = s*(4-5*a)+t*(20*(1-a)))
    (h₃ : r^5*(5*r-6*a) = s*(5-6*a)+t*(30*(1-a))) : False := by
  have hrp : r-1≠0 := by grind only
  have rr : r^2≠0 := squareNonzero split hr
  have rrr : r^3≠0 := cubeNonzero split hr
  have dr : (r-1)^2≠0 := squareNonzero split hrp
  by_cases e : a=1
  · subst a
    have m0 : r^2*(2*r-3) = -s := by grind only
    have m1 : r^3*(3*r-4) = -s := by grind only
    have d : -(3:R)*r^2*(r-1)^2 = 0 := by
      calc
        _ = r^2*(2*r-3)-r^3*(3*r-4) := by grind only
        _ = 0 := by rw [m0,m1]; grind only
    have hn3 : -(3:R)≠0 := negNonzero h3
    exact productNonzero split (productNonzero split hn3 rr) dr d
  · have da : a-1≠0 := by grind only
    have ⟨mf,mg⟩ := twoMinorFactors a r s t h₀ h₁ h₂ h₃
    have f0 : firstResidue a r=0 := (split _ _ mf).resolve_left
      (productNonzero split (productNonzero split (productNonzero split h12 rr) da) dr)
    have g0 : nextResidue a r=0 := (split _ _ mg).resolve_left
      (productNonzero split (productNonzero split (productNonzero split h20 rrr) da) dr)
    have d : -a*(a-1)^2=0 := by
      rw [← residueElimination a r,f0,g0]
      grind only
    have dan : -a≠0 := negNonzero ha
    have daa : (a-1)^2≠0 := squareNonzero split da
    exact productNonzero split dan daa d

end RKResearch.ERK12InvariantOneExceptional

#print axioms RKResearch.ERK12InvariantOneExceptional.twoMinorFactors
#print axioms RKResearch.ERK12InvariantOneExceptional.noExceptionalReceiver

