module

public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Tactic.Ring

/-! Exact undivided factor in the two-copy weighted mixed condition.
This is a ring identity, with no Hankel nonzero or field hypothesis. -/

@[expose] public section

namespace RKResearch.Certified.DIRK12MixedHankelCancellation

def H {R : Type*} [CommRing R] (n₀ n₁ n₂ : R) : R := n₀*n₂-n₁^2
def N {R : Type*} [CommRing R] (n₀ n₁ n₂ n₃ : R) : R := n₀*n₃-n₁*n₂
def T {R : Type*} [CommRing R] (n₁ n₂ n₃ : R) : R := n₁*n₃-n₂^2

theorem hankel_cancellation {R : Type*} [CommRing R] (n₀ n₁ n₂ n₃ : R) :
    N n₀ n₁ n₂ n₃ * n₁ - T n₁ n₂ n₃ * n₀ = n₂ * H n₀ n₁ n₂ := by
  simp only [H,N,T]
  ring

def J {R : Type*} [CommRing R] (n₀ n₁ n₂ n₃ m₀ m₁ m₂ : R) : R :=
  H n₀ n₁ n₂ * m₂ - N n₀ n₁ n₂ n₃ * m₁ + T n₁ n₂ n₃ * m₀
def L {R : Type*} [CommRing R] (n₀ n₁ m₀ m₁ : R) : R := n₁*m₀-n₀*m₁

def theta {R : Type*} [CommRing R] (n₀ n₁ n₂ m₀ m₁ m₂ v₀ v₁ v₂ : R) : R :=
  m₂ * L n₀ n₁ v₀ v₁ - v₂ * L n₀ n₁ m₀ m₁ + n₂*(m₀*v₁-m₁*v₀)

theorem cross_factor {R : Type*} [CommRing R]
    (n₀ n₁ n₂ n₃ m₀ m₁ m₂ v₀ v₁ v₂ : R) :
    J n₀ n₁ n₂ n₃ m₀ m₁ m₂ * (6 * L n₀ n₁ v₀ v₁) -
      J n₀ n₁ n₂ n₃ v₀ v₁ v₂ * (6 * L n₀ n₁ m₀ m₁)
      = 6 * H n₀ n₁ n₂ * theta n₀ n₁ n₂ m₀ m₁ m₂ v₀ v₁ v₂ := by
  simp only [J,L,H,N,T,theta]
  ring

end RKResearch.Certified.DIRK12MixedHankelCancellation
