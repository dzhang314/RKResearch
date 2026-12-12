module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1RawInternalCutoff
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! First-order polynomial quotient helpers. A polynomial
whose constant is a unit maps to a unit in the short quotient,
with an explicit inverse for the square-zero perturbation. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open Polynomial

variable {R S : Type*} [CommRing R] [CommRing S]

noncomputable def i38SecondIdeal (R : Type*) [CommRing R] : Ideal R[X] :=
  Ideal.span ({(X:R[X])^2}:Set R[X])

abbrev I38SecondQuotient (R : Type*) [CommRing R] :=
  R[X] ⧸ i38SecondIdeal R

noncomputable def i38SecondMap (R : Type*) [CommRing R] : R[X]→+*I38SecondQuotient R :=
  Ideal.Quotient.mk (i38SecondIdeal R)

theorem i38_second_map_zero_iff (P : R[X]) :
    i38SecondMap R P=0 ↔ (X:R[X])^2∣P := by
  change Ideal.Quotient.mk (i38SecondIdeal R) P=0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem,i38SecondIdeal,Ideal.mem_span_singleton]

theorem i38_second_map_square :
    (i38SecondMap R (X:R[X]))^2=0 := by
  rw [←map_pow]
  exact (i38_second_map_zero_iff ((X:R[X])^2)).mpr dvd_rfl

theorem i38_first_map_delta_nil (f : R[X]→+*S) (sq : (f (X:R[X]))^2=0) (P : R[X]) :
    (f (P-C (P.coeff 0)))^2=0 := by
  have z : (P-C (P.coeff 0)).coeff 0=0 := by simp only [coeff_sub,coeff_C_zero,sub_self]
  obtain ⟨q,h⟩:=X_dvd_iff.mpr z
  rw [h,map_mul,mul_pow,sq,zero_mul]

theorem i38_first_map_unit_of_constant (f : R[X]→+*S) (sq : (f (X:R[X]))^2=0) (P : R[X])
    (live : IsUnit (P.coeff 0)) : IsUnit (f P) := by
  let a:=f (C (P.coeff 0))
  let n:=f (P-C (P.coeff 0))
  have ns : n^2=0 := i38_first_map_delta_nil f sq P
  have u : IsUnit a := (live.map C).map f
  obtain ⟨w,iw⟩:=isUnit_iff_exists_inv.mp u
  have e : f P=a+n := by
    change f P=f (C (P.coeff 0))+f (P-C (P.coeff 0))
    rw [←map_add]
    congr 1
    ring
  rw [e]
  refine isUnit_iff_exists_inv.mpr ⟨w-w^2*n,?_⟩
  linear_combination (1-w*n)*iw-w^2*ns

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
