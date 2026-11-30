module

public import Mathlib.Tactic.Ring.Basic

/-! Scalar certificates for the eight-clock double-fibre structural reduction. -/

@[expose] public section
namespace RKCert.Research.SDIRKEightAllDirtyEightClockRank

theorem shifted_double_product {R : Type*} [CommRing R]
    (B A L pi theta g₁ g₂ : R) (hp : B*g₁*g₂ = -L) (hs : B*(g₁+g₂) = -A) :
    B*(pi*g₁-theta)*(pi*g₂-theta) = -(L*pi^2-A*pi*theta-B*theta^2) := by
  calc
    B*(pi*g₁-theta)*(pi*g₂-theta) =
        pi^2*(B*g₁*g₂)-pi*theta*(B*(g₁+g₂))+B*theta^2 := by ring1
    _ = _ := by rw [hp,hs]; ring1

theorem shifted_norm {R : Type*} [CommRing R]
    (v₁ v₂ e₁ e₂ : R) (h : v₁*e₁+v₂*e₂=0) :
    v₁*e₁^2+v₂*e₂^2 = -(e₁*e₂)*(v₁+v₂) := by
  calc
    v₁*e₁^2+v₂*e₂^2 =
        (e₁+e₂)*(v₁*e₁+v₂*e₂)-(e₁*e₂)*(v₁+v₂) := by ring1
    _ = _ := by rw [h,mul_zero,zero_sub]; ring1

theorem canceled_double_first_moment {K : Type*} [Field K]
    (v₁ v₂ g₁ g₂ : K) (h : v₁+v₂=0) (hv : v₁≠0) (hg : g₁≠g₂) :
    v₁*g₁+v₂*g₂≠0 := by
  have hpoly : v₁*g₁+v₂*g₂=v₁*(g₁-g₂)+(v₁+v₂)*g₂ := by ring1
  rw [hpoly,h,zero_mul,add_zero]
  exact mul_ne_zero hv (sub_ne_zero.mpr hg)

theorem inverse_square_quadratic_clearing {R : Type*} [CommRing R]
    (A B L g : R) (h : A*g+B*g^2=L) :
    (A+B*g)^2=A^2+B*L+A*B*g := by
  calc
    (A+B*g)^2 = A^2+B*(A*g+B*g^2)+A*B*g := by ring1
    _ = _ := by rw [h]

theorem linear_primitive_at_its_root {R : Type*} [CommRing R]
    (c r m : R) :
    c*(r^2-m^2)-2*c*r*(r+m)= -(c*(r+m)^2) := by ring1

end RKCert.Research.SDIRKEightAllDirtyEightClockRank
