module

public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Algebra.GroupWithZero.Units.Basic

/-! Scalar gates for genuine arithmetic front and centered reflected star.
The paid chart and rank ingress are surveyed in the accompanying source proof. -/

@[expose] public section
namespace RKCert.Research.SDIRKEightAsymmetricRearStar

theorem arithmetic_coeff_bezout {R : Type*} [CommRing R] (u : R) :
    -(1+2*u-u^2)*(4*u^3-12*u^2+3*u+2) -
      (1+4*u-2*u^2)*(-2+u+4*u^2-u^3) = 2*u^2*(u-2)*(u-1)^2 := by
  ring1

theorem degree_drop_gaps {K : Type*} [Field K] (u : K)
    (h2 : (2:K) ≠ 0) (hu : u ≠ 0)
    (h : -(1+2*u-u^2)*(4*u^3-12*u^2+3*u+2) -
      (1+4*u-2*u^2)*(-2+u+4*u^2-u^3) = 0) : u=1 ∨ u=2 := by
  have H : 2*u^2*(u-2)*(u-1)^2=0 := (arithmetic_coeff_bezout u).symm.trans h
  by_contra hc
  have h1 : u-1 ≠ 0 := sub_ne_zero.mpr (fun e => hc (Or.inl e))
  have h3 : u-2 ≠ 0 := sub_ne_zero.mpr (fun e => hc (Or.inr e))
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero h2 (pow_ne_zero _ hu)) h3)
    (pow_ne_zero _ h1)) H

def alpha {R : Type*} [CommRing R] (k₀ k₁ k₂ k₃ : R) : R :=
  2*(k₀+k₁+k₂+k₃+1)-k₀-k₁

def scaledPhi {R : Type*} [CommRing R] (k₀ k₁ k₂ k₃ s z : R) : R :=
  let a := alpha k₀ k₁ k₂ k₃
  k₀+(k₂-a)*s +(k₁+k₃*s)*z +(a+s)*z^2

theorem star_scale_at_pair {R : Type*} [CommRing R] (k₀ k₁ k₂ k₃ s z : R)
    (hz : z^2=s) :
    scaledPhi k₀ k₁ k₂ k₃ s z = k₀+k₁*z+k₂*z^2+k₃*z^3+z^4 := by
  rw [← hz]
  unfold scaledPhi alpha
  ring1

theorem star_scale_at_endpoint {R : Type*} [CommRing R] (k₀ k₁ k₂ k₃ s : R) :
    scaledPhi k₀ k₁ k₂ k₃ s 1 = (2-s)*(k₀+k₁+k₂+k₃+1) := by
  unfold scaledPhi alpha
  ring1

theorem scaled_product {R : Type*} [CommRing R] (l j r mu : R) (hm : mu=l*j) :
    r*(r*mu)=(r*l)*(r*j) := by
  rw [hm]
  ring1

end RKCert.Research.SDIRKEightAsymmetricRearStar

#print axioms RKCert.Research.SDIRKEightAsymmetricRearStar.degree_drop_gaps
#print axioms RKCert.Research.SDIRKEightAsymmetricRearStar.star_scale_at_pair
#print axioms RKCert.Research.SDIRKEightAsymmetricRearStar.star_scale_at_endpoint
