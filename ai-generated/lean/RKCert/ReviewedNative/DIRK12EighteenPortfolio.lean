module

public import RKCert.ReviewedNative.DIRK12EighteenPortfolioCuts
public import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.Tactic.Ring

@[expose] public section

namespace RKResearch.Certified.DIRK12EighteenPortfolio

local notation "D₀" => DIRK12RationalEighteenFlag.D
local notation "D₁" => DIRK12RationalEighteenCompanionFlag.D
def c₀ : ℤ := -2044620742204598247621771914812545882658173725300958044355396837050187361
def c₁ : ℤ := 2295372624166902312410477
def G : ℤ := 71700791500800

theorem cover_bezout : c₀*D₀+c₁*D₁ = G := by decide +kernel
theorem cover_factorial : (Nat.factorial 12:ℤ)^2=3200*G := by decide +kernel

variable {R : Type*} [CommRing R]

theorem cover_sum_unit (h12 : IsUnit (Nat.factorial 12:R)) :
    IsUnit ((c₀:R)*(D₀:R)+(c₁:R)*(D₁:R)) := by
  have h := h12.pow 2
  have hG := congrArg (Int.castRingHom R) cover_factorial
  simp only [map_mul,map_pow,map_natCast,map_ofNat] at hG
  change (Nat.factorial 12:R)^2=(3200:R)*(G:R) at hG
  rw [hG] at h
  have hh : IsUnit (G:R) := (IsUnit.mul_iff.mp h).2
  have hC := congrArg (Int.castRingHom R) cover_bezout
  simp only [map_mul,map_add] at hC
  change (c₀:R)*(D₀:R)+(c₁:R)*(D₁:R)=(G:R) at hC
  rwa [hC]

theorem cover_scales (h12 : IsUnit (Nat.factorial 12:R)) :
    ∃ r s : R, r*(D₀:R)+s*(D₁:R)=1 := by
  obtain ⟨t,ht⟩ := (cover_sum_unit h12).exists_right_inv
  refine ⟨(c₀:R)*t,(c₁:R)*t,?_⟩
  calc
    _ = ((c₀:R)*(D₀:R)+(c₁:R)*(D₁:R))*t := by ring
    _ = 1 := ht

/-- Either literal specializes over every admissible local coefficient ring. -/
theorem exists_exact_local [Nontrivial R] [IsLocalRing R]
    (h12 : IsUnit (Nat.factorial 12:R)) : WidthEighteen R := by
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add (cover_sum_unit h12) with h₀|h₁
  · exact DIRK12RationalEighteenFlag.exists_exact_localization (IsUnit.mul_iff.mp h₀).2
  · exact DIRK12RationalEighteenCompanionFlag.exists_exact_localization (IsUnit.mul_iff.mp h₁).2

/-- Clean rings can choose the literals on complementary idempotent pieces.
The clean premise is stated explicitly and has no assumption of locality. -/
theorem exists_exact_clean [Nontrivial R] (h12 : IsUnit (Nat.factorial 12:R))
    (hclean : ∀ x : R, ∃ e w : R, e*e=e ∧ IsUnit w ∧ x=e+w) :
    WidthEighteen R := by
  obtain ⟨r,s,hrs⟩ := cover_scales h12
  obtain ⟨e,w,he,hw,hx⟩ := hclean (r*(D₀:R))
  obtain ⟨wi,hwi⟩ := hw.exists_right_inv
  let f : R := 1-e
  have hf : f*f=f := by
    calc
      _ = 1-2*e+e*e := by dsimp [f]; ring
      _ = f := by rw [he]; dsimp [f]; ring
  have hfe : f*e=0 := by dsimp [f]; rw [sub_mul,one_mul,he,sub_self]
  have hef : e*f=0 := by rw [mul_comm,hfe]
  have hc : 1-f=e := by dsimp [f]; ring
  let u : R := f*r*wi
  let v : R := -(e*s*wi)
  have hs : s*(D₁:R)=1-r*(D₀:R) :=
    eq_sub_of_add_eq (by simpa only [add_comm] using hrs)
  have hu : (D₀:R)*u=f := by
    calc
      _ = f*(r*(D₀:R))*wi := by dsimp [u]; ring
      _ = f*(e+w)*wi := by rw [hx]
      _ = f*(w*wi) := by rw [mul_add,hfe,zero_add,mul_assoc]
      _ = f := by rw [hwi,mul_one]
  have hv : (D₁:R)*v=1-f := by
    rw [hc]
    calc
      _ = -(e*(s*(D₁:R))*wi) := by dsimp [v]; ring
      _ = -(e*(f-w)*wi) := by rw [hs,hx]; dsimp [f]; ring
      _ = e*(w*wi) := by rw [mul_sub,hef,zero_sub,neg_mul,neg_neg,mul_assoc]
      _ = e := by rw [hwi,mul_one]
  have hu' : f*u=u := by dsimp [u]; rw [←mul_assoc,←mul_assoc,hf]
  have hv' : (1-f)*v=v := by
    rw [hc]
    dsimp [v]
    calc
      _ = -((e*e)*s*wi) := by ring
      _ = _ := by rw [he]
  exact exists_exact_of_projected_scales hf hu hv hu' hv'

end RKResearch.Certified.DIRK12EighteenPortfolio

#print axioms RKResearch.Certified.DIRK12EighteenPortfolio.exists_exact_local
#print axioms RKResearch.Certified.DIRK12EighteenPortfolio.exists_exact_clean
