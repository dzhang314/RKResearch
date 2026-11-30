module

public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum

/-! Portable scalar identities for the actual fifth and the new fourth singleton. -/

@[expose] public section
namespace RKCert.Research.SDIRKEightSingletonFourthRank

theorem trace_after_front_fit {R : Type*} [CommRing R]
    (cz c0 c2 x0 x2 f0 f2 u0 u2 θ : R)
    (hx0 : x0=f0-θ*u0) (hx2 : x2=f2-θ*u2)
    (ht : cz+c0*x0+c2*x2=0) :
    θ*(c0*u0+c2*u2)=cz+c0*f0+c2*f2 := by
  rw [hx0,hx2] at ht
  linear_combination -ht

theorem singleton_trace_elimination {R : Type*} [CommRing R]
    (l χ f u θ hd hn : R) (hp : l=χ*(f-θ*u+θ*χ)) (ht : θ*hd=hn) :
    hd*(l-χ*f)+hn*(χ*u-χ^2)=0 := by
  rw [hp, ← ht]
  ring1

theorem paired_affine_minor {R : Type*} [CommRing R]
    (a a' b b' x : R) (ha : a+x*a'=0) (hb : b+x*b'=0) : a*b'-b*a'=0 := by
  linear_combination b'*ha - a'*hb

theorem fifth_own_double_cross {R : Type*} [CommRing R]
    (d r s r₀ s₀ g a b : R)
    (hr : r=a*d) (hs : s=b*d)
    (h₁ : r₀+a*g=1) (h₂ : s₀+b*g=0) : r*s₀+s*(1-r₀)=0 := by
  rw [hr,hs]
  linear_combination (a*d)*h₂ - (b*d)*h₁

abbrev kap {R : Type*} [CommRing R] (u : R) : R := 1+2*u-u^2
abbrev d₀ {R : Type*} [CommRing R] (u : R) : R := -2+u+4*u^2-u^3
abbrev f₀ {R : Type*} [CommRing R] (u : R) : R := (u-2)*(4*u^2+u-2)
abbrev q₀ {R : Type*} [CommRing R] (u : R) : R := u^5-6*u^4+8*u^3+8*u^2-3*u-2
abbrev aₙ {R : Type*} [CommRing R] (u : R) : R := -(u-2)*(u^2+u-1)
abbrev bₙ {R : Type*} [CommRing R] (u : R) : R := (u-2)*(u-1)^2
abbrev cₙ {R : Type*} [CommRing R] (u : R) : R := 2*u^3-8*u^2+u+2
abbrev pₙ {R : Type*} [CommRing R] (u : R) : R := u^5-9*u^4+14*u^3+16*u^2-6*u-4

def jNumer {R : Type*} [CommRing R] (u w : R) : R :=
  3*(d₀ u-2*aₙ u)*w+3*(aₙ u-bₙ u)*w^2+bₙ u*w^3+bₙ u-3*aₙ u

theorem arithmetic_fq_bezout {R : Type*} [CommRing R] (u : R) :
    (693*u^4-3756*u^3+3376*u^2+7432*u+2353)*f₀ u +
      (-2772*u^2+3243*u+4610)*q₀ u=192 := by ring1

theorem fourth_primitive_factor {R : Type*} [CommRing R] (u w : R)
    (hW : w*q₀ u= -(kap u*f₀ u)) :
    q₀ u^3 * jNumer u w =
      -2*u^3*(u-2)^2*(u-1)^3*(4*u^2+u-2)*cₙ u*pₙ u := by
  calc
    q₀ u^3 * jNumer u w =
        3*(d₀ u-2*aₙ u)*(w*q₀ u)*q₀ u^2 +
        3*(aₙ u-bₙ u)*(w*q₀ u)^2*q₀ u + bₙ u*(w*q₀ u)^3 +
        (bₙ u-3*aₙ u)*q₀ u^3 := by unfold jNumer; ring1
    _ = _ := by rw [hW]; ring1

theorem new_fourth_coefficient_nonzero {K : Type*} [Field K] [CharZero K]
    (u w g : K) (hu : u≠0) (hw : w≠0) (hw₁ : w≠u) (hw₂ : w≠2*u)
    (hk : kap u≠0) (hpaid : 2*(kap u*f₀ u+q₀ u*w)*g = kap u*jNumer u w) :
    kap u*f₀ u+q₀ u*w ≠ 0 := by
  intro hQ
  have hj : jNumer u w=0 := by
    have hm : kap u*jNumer u w=0 := by simpa [hQ] using hpaid.symm
    exact (mul_eq_zero.mp hm).resolve_left hk
  have hq : q₀ u≠0 := by
    intro hz
    have hmul : kap u*f₀ u=0 := by simpa only [hz, zero_mul, add_zero] using hQ
    have hzf := (mul_eq_zero.mp hmul).resolve_left hk
    have hBez := arithmetic_fq_bezout u
    rw [hz,hzf,mul_zero,mul_zero,add_zero] at hBez
    exact (by norm_num : (192 : K)≠0) hBez.symm
  have hf : f₀ u≠0 := by
    intro hz
    have hm : q₀ u*w=0 := by simpa only [hz,mul_zero,zero_add] using hQ
    exact hw ((mul_eq_zero.mp hm).resolve_left hq)
  have hs := (mul_ne_zero_iff.mp hf)
  have hu₁ : u-1≠0 := by
    intro hz
    have he : u=1 := sub_eq_zero.mp hz
    subst u
    have hl : 6*(w-1)=0 := by
       norm_num at hQ
       linear_combination hQ
    exact hw₁ (sub_eq_zero.mp ((mul_eq_zero.mp hl).resolve_left (by norm_num)))
  have hc : cₙ u ≠ 0 := by
    intro hz
    have he : 2*u*q₀ u+kap u*f₀ u= -(d₀ u*cₙ u) := by ring1
    rw [hz,mul_zero,neg_zero] at he
    have hm : (w-2*u)*q₀ u=0 := by linear_combination hQ-he
    exact hw₂ (sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right hq))
  have hp : pₙ u ≠ 0 := by
    intro hz
    have he : u*q₀ u+kap u*f₀ u=(u-1)*pₙ u := by ring1
    rw [hz,mul_zero] at he
    have hm : (w-u)*q₀ u=0 := by linear_combination hQ-he
    exact hw₁ (sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right hq))
  have hW : w*q₀ u = -(kap u*f₀ u) := by linear_combination hQ
  have hf0 := (fourth_primitive_factor u w hW).symm
  rw [hj,mul_zero] at hf0
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (by norm_num) (pow_ne_zero 3 hu)) (pow_ne_zero 2 hs.1))
      (pow_ne_zero 3 hu₁)) hs.2) hc) hp) hf0

end RKCert.Research.SDIRKEightSingletonFourthRank
