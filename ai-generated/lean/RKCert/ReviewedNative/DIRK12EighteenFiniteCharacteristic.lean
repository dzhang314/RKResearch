module

public import RKCert.ReviewedNative.DIRK12EighteenPortfolio
public import RKCert.ReviewedNative.ERK9FifteenFiniteCharacteristic
import Mathlib.Tactic.Ring

@[expose] public section

/-! Positive characteristic gives a scalar idempotent by repetition of
integer powers. The full target ring need not be finite, reduced, or clean. -/
namespace RKResearch.Certified.DIRK12EighteenPortfolio
open RKResearch

local notation "D₀" => DIRK12RationalEighteenFlag.D
local notation "D₁" => DIRK12RationalEighteenCompanionFlag.D
variable {R : Type*} [CommRing R] [Nontrivial R]

theorem exists_exact_if_scalar_power_idempotent
    (h12 : IsUnit (Nat.factorial 12:R)) (n : ℕ) (hn : 0<n)
    (hi : IsIdempotentElem ((D₀:R)^n)) : WidthEighteen R := by
  let a : R := (D₀:R)
  let b : R := (D₁:R)
  let e : R := a^n
  have he : e*e=e := hi
  have he' : (1-e)*(1-e)=1-e := calc
    _ = 1-2*e+e*e := by ring
    _ = _ := by rw [he]; ring
  have hz : (1-e)*e=0 := by rw [sub_mul,one_mul,he,sub_self]
  obtain ⟨r,s,hrs⟩ := cover_scales h12
  change r*a+s*b=1 at hrs
  let z : R := (1-e)*r*a
  have hzNil : IsNilpotent z := by
    refine ⟨n,?_⟩
    have h' : (1-e)^n=1-e :=
      (show IsIdempotentElem (1-e) from he').pow_eq (Nat.ne_of_gt hn)
    calc
      z^n = (1-e)^n*r^n*a^n := by simp only [z,mul_pow]
      _ = ((1-e)*e)*r^n := by rw [h']; change (1-e)*r^n*e=_; ring
      _ = 0 := by rw [hz,zero_mul]
  obtain ⟨w,hw⟩ := hzNil.isUnit_one_sub
  let v : R := ↑(w⁻¹)
  have hv : (1-z)*v=1 := by rw [← hw]; exact w.mul_inv
  let d₀ := e*a^(n-1)
  let d₁ := (1-e)*s*v
  have hd₀ : a*d₀=e := calc
    _ = e*a^((n-1)+1) := by simp only [d₀,pow_succ]; ring
    _ = e*e := by rw [Nat.sub_add_cancel (by omega : 1≤n)]
    _ = e := he
  have hz' : (1-e)*z=z := by
    dsimp only [z]
    calc
      _ = (((1-e)*(1-e))*r)*a := by ring
      _ = _ := by rw [he']
  have hs : s*b=1-r*a := eq_sub_of_add_eq (by simpa only [add_comm] using hrs)
  have hs' : (1-e)*s*b=(1-e)*(1-z) := calc
    _ = (1-e)*(s*b) := by ring
    _ = (1-e)-z := by rw [hs]; dsimp [z]; ring
    _ = _ := by rw [mul_sub,mul_one,hz']
  have hd₁ : b*d₁=1-e := calc
    _ = ((1-e)*s*b)*v := by dsimp [d₁]; ring
    _ = _ := by rw [hs',mul_assoc,hv,mul_one]
  have cp₀ : e*d₀=d₀ := by
    dsimp only [d₀]
    rw [←mul_assoc,he]
  have cp₁ : (1-e)*d₁=d₁ := by
    dsimp only [d₁]
    calc
      _ = (((1-e)*(1-e))*s)*v := by ring
      _ = _ := by rw [he']
  exact exists_exact_of_projected_scales he hd₀ hd₁ cp₀ cp₁

theorem exists_exact_positive_characteristic {p : ℕ} [CharP R p] (hp : p≠0)
    (h12 : IsUnit (Nat.factorial 12:R)) : WidthEighteen R := by
  let : NeZero p := ⟨hp⟩
  let f : ZMod p →+* R := ZMod.castHom (dvd_refl p) R
  obtain ⟨n,hn,hi⟩ :=
    ERK9FifteenLocalRing.finite_idempotent_power (D₀:ZMod p)
  change (D₀:ZMod p)^n*(D₀:ZMod p)^n=(D₀:ZMod p)^n at hi
  have H := congrArg f hi
  simp only [map_mul,map_pow,map_intCast] at H
  exact exists_exact_if_scalar_power_idempotent h12 n hn H

end RKResearch.Certified.DIRK12EighteenPortfolio

#print axioms RKResearch.Certified.DIRK12EighteenPortfolio.exists_exact_positive_characteristic
