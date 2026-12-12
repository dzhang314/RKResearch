module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1A01ReflectedCheck
public import RKCert.ReviewedNative.SmallIntegerRootResidue
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1A01ResiduePolynomial
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! Reduce the exact certified six coordinates in the one actual
oriented residue map. This is independent of the earlier integer
fit and checks just three cleared coefficients modulo 1031. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open IntegerPolyRootReplay
open RKResearch.Certified.CubicCubicQuadraticReplay (v2 v3)
open VerticalCenter1Model (centerOneCubic)

private def a01PrimeDelta (n : ℕ) (p : A01Opening) (c : ℤ) : ℤ :=
  ((2:ℤ)^46*7^4)*(1470:ℤ)^n*(p.1+559*p.2)-(1470:ℤ)^42*c

private theorem a01_prime_delta_check :
    a01PrimeDelta 0 candidateA01Exact.1 898 % 1031=0 ∧
    a01PrimeDelta 1 candidateA01Exact.2.1 926 % 1031=0 ∧
    a01PrimeDelta 2 candidateA01Exact.2.2 558 % 1031=0 := by
  refine ⟨?_,?_,?_⟩
  all_goals decide

theorem a01_residue_data : candidateA01Mod=[898,926,558] := rfl

variable {R S : Type*} [CommRing R] [CommRing S]

private theorem a01_mod_zero_cast (hp : (1031:R)=0) {c : ℤ} (h : c % 1031=0) : (c:R)=0 := by
  have hp' : ((1031:ℤ):R)=0 := by simpa only [Int.cast_ofNat] using hp
  rw [←SmallResidue.cast_emod 1031 c hp',h,Int.cast_zero]

private theorem a01_cleared_of_casts (p : A01Six) (x : R)
    (h₀ : (a01PrimeDelta 0 p.1 898:R)=0)
    (h₁ : (a01PrimeDelta 1 p.2.1 926:R)=0)
    (h₂ : (a01PrimeDelta 2 p.2.2 558:R)=0) :
    ((2:R)^46*7^4)*a01SixRead ((1470:R)*x) (559:R) p=
      (1470:R)^42*centerOneA01ResidueValue x := by
  simp only [a01PrimeDelta,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_add,Int.cast_ofNat] at h₀ h₁ h₂
  simp only [a01SixRead,a01OpeningRead,v3,v2,centerOneA01ResidueValue]
  linear_combination h₀+x*h₁+x^2*h₂

theorem a01_cleared_oriented_read (x : R) (hp : (1031:R)=0) :
    ((2:R)^46*7^4)*a01SixRead ((1470:R)*x) (559:R) candidateA01Exact=
      (1470:R)^42*centerOneA01ResidueValue x := by
  obtain ⟨h₀,h₁,h₂⟩:=a01_prime_delta_check
  exact a01_cleared_of_casts candidateA01Exact x (a01_mod_zero_cast hp h₀)
    (a01_mod_zero_cast hp h₁) (a01_mod_zero_cast hp h₂)

theorem a01_residue_scale_unit (hp : (1031:R)=0) : IsUnit (1470:R) := by
  refine isUnit_iff_exists_inv.mpr ⟨876,?_⟩
  linear_combination (1249:R)*hp

/-- The same map sends the chosen exact root and clean opening.
Only its oriented coefficient is read, not any diagonal slope. -/
theorem center_one_A01_oriented_read [IsDomain R] [CharZero R] [IsDomain S]
    (f : R→+*S) (a u : R) (clean : u^2=1+2*u) (cubic : centerOneCubic u a=0) (live : a≠0)
    (hp : (1031:S)=0) (orient : f u=559) :
    f (centerOneA01 a u)=centerOneA01ResidueValue (f a) := by
  have scaled : (1470:R)^42*centerOneA01 a u=
      ((2:R)^46*7^4)*a01SixRead ((1470:R)*a) u candidateA01Exact := by
    calc
      _=((2:R)^46*7^4)*((1470:R)^42*centerOneUnscaledA01 a u) := by
        unfold centerOneA01
        ring
      _=_ := by rw [actual_A01_exact_candidate a u clean cubic live]
  have h:=congrArg f scaled
  simp only [map_mul,map_pow,map_ofNat,a01_six_read_map,orient] at h
  rw [a01_cleared_oriented_read (f a) hp] at h
  exact mul_left_cancel₀ (pow_ne_zero 42 (a01_residue_scale_unit hp).ne_zero) h

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
