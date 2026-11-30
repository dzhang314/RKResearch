module

public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring.Basic

/-! Exact scalar consequences of two genuine shared-endpoint star heads. -/

@[expose] public section
namespace RKCert.Research.SDIRKEightSharedDStarsScalar

theorem star_legendre4_remainder {R : Type*} [CommRing R] (t w : R) :
    (35*t^4-30*t^2+3) - (35*w^2-110*w+3+(220-140*w)*t) =
      (t^2-2*t+w)*(35*t^2+70*t+110-35*w) := by ring1

theorem star_cubic_remainder {R : Type*} [CommRing R] (t d w r : R) :
    (t+d)*(t^2-r) - ((4-w+2*d-r)*t-((2+d)*w+d*r)) =
      (t^2-2*t+w)*(t+d+2) := by ring1

theorem star_shared_mesh {K : Type*} [Field K] [CharZero K] (d U V s r : K)
    (hd : d≠0) (hu : U≠0) (hs : s≠0)
    (h₀ : 29*s=29-16*V) (h₁ : s*(29-16*U)=29)
    (hN0 : s*((2+d)*U+d*r)=(d-2)*V+d*r)
    (hN1 : s*(4-U+2*d-r)=4-V-2*d-r) :
    8*r= -29 ∧ 8*(2-d)*U+29*d=0 := by
  have hx : (16:K)*(s*U+V)=0 := by linear_combination h₀-h₁
  have hy : s*U+V=0 := (mul_eq_zero.mp hx).resolve_left (by norm_num)
  have hv : V= -(s*U) := by linear_combination hy
  have hl : 29*(s-1)=16*s*U := by linear_combination h₁
  have hT : d*(2*s*U+r*(s-1))=0 := by
    rw [hv] at hN0
    linear_combination hN0
  have hr0 : d*s*U*(58+16*r)=0 := by linear_combination 29*hT - d*r*hl
  have hr1 := (mul_eq_zero.mp hr0).resolve_left (mul_ne_zero (mul_ne_zero hd hs) hu)
  have hR : 8*r= -29 := by linear_combination (1/2:K)*hr1
  have hw : (s-1)*(4-r)-2*s*U+2*d*(s+1)=0 := by
    rw [hv] at hN1
    linear_combination hN1
  have hS : 64*s*U+58*d*(s+1)=0 := by
    linear_combination 29*hw-(4-r)*hl+2*s*U*hR
  have hz : (4*s)*(8*(2-d)*U+29*d)=0 := by linear_combination hS+2*d*h₁
  exact ⟨hR,(mul_eq_zero.mp hz).resolve_left (mul_ne_zero (by norm_num) hs)⟩

end RKCert.Research.SDIRKEightSharedDStarsScalar
