module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1RawQOrderTwo
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1RawInternalWeighted
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveHistoricalMinorPolynomial
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! Compare the literal stripped minors modulo the seventh power
by working in that quotient ring. The actual stripped vector
is constructed from the approximation; no small element is
cancelled or inverted. Homogeneity restores the factor τ³². -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
open VerticalHistorical (historicalInternalMinor historical_internal_minor_map
  historical_internal_minor_homogeneous)
open Moment.PrincipalPower

variable {R : Type*} [CommRing R]

private theorem near_iff_quotient_eq (τ : R) (n : ℕ) (a b : R) :
    Near τ n a b ↔
      Ideal.Quotient.mk (Ideal.span ({τ^n}:Set R)) a=
        Ideal.Quotient.mk (Ideal.span ({τ^n}:Set R)) b := by
  let f:=Ideal.Quotient.mk (Ideal.span ({τ^n}:Set R))
  change (τ^n∣a-b) ↔ f a=f b
  rw [←sub_eq_zero,←map_sub]
  constructor
  · intro h
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr h)
  · intro h
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)

private theorem raw_q_close_nine (τ g h u v : R) (near : Near τ 9 g h) (i : Fin 4) :
    Near τ 9 (centerOneRawReducedQ g u v i) (centerOneRawReducedQ h u v i) := by
  let f:=Ideal.Quotient.mk (Ideal.span ({τ^9}:Set R))
  have hfg : f g=f h := (near_iff_quotient_eq τ 9 g h).mp near
  apply (near_iff_quotient_eq τ 9 _ _).mpr
  change f (centerOneRawReducedQ g u v i)=f (centerOneRawReducedQ h u v i)
  simp only [center_one_raw_reduced_q_map,hfg]

/-- The intermediate comparison is explicitly in R/(τ⁷).
The same theorem then restores the full 32 powers, hence 39. -/
theorem center_one_raw_internal_near39_of_stripped (τ g h u v : R) (rHat : Fin 4→R)
    (diag : Near τ 9 g h) (qHat : ∀i,centerOneRawReducedQ h u v i=τ^2*rHat i) :
    Near τ 39 (centerOneRawInternal g u v) (τ^32*historicalInternalMinor h u v rHat) := by
  have q (i : Fin 4) : τ^9∣centerOneRawReducedQ g u v i-centerOneRawReducedQ h u v i :=
    raw_q_close_nine τ g h u v diag i
  choose k hk using q
  let r : Fin 4→R:=fun i=>rHat i+τ^7*k i
  have qr (i : Fin 4) : centerOneRawReducedQ g u v i=τ^2*r i := by
    have e:=hk i
    rw [qHat i] at e
    change centerOneRawReducedQ g u v i=τ^2*(rHat i+τ^7*k i)
    linear_combination e
  have rNear (i : Fin 4) : Near τ 7 (r i) (rHat i) := by
    refine ⟨k i,?_⟩
    change (rHat i+τ^7*k i)-rHat i=τ^7*k i
    ring
  have stripped : Near τ 7 (historicalInternalMinor g u v r) (historicalInternalMinor h u v rHat) := by
    let f:=Ideal.Quotient.mk (Ideal.span ({τ^7}:Set R))
    have hfg : f g=f h := (near_iff_quotient_eq τ 7 g h).mp
      (near_shrink (by decide : 7≤9) diag)
    have hfr : (fun i=>f (r i))=(fun i=>f (rHat i)) :=
      funext (fun i=>(near_iff_quotient_eq τ 7 (r i) (rHat i)).mp (rNear i))
    apply (near_iff_quotient_eq τ 7 _ _).mpr
    change f (historicalInternalMinor g u v r)=f (historicalInternalMinor h u v rHat)
    simp only [historical_internal_minor_map,hfg,hfr]
  have raw : centerOneRawInternal g u v=(τ^2)^16*historicalInternalMinor g u v r := by
    change historicalInternalMinor g u v (centerOneRawReducedQ g u v)=_
    rw [funext qr,historical_internal_minor_homogeneous]
  obtain ⟨c,hc⟩:=stripped
  refine ⟨c,?_⟩
  rw [raw,←pow_mul]
  change τ^32*historicalInternalMinor g u v r-τ^32*historicalInternalMinor h u v rHat=τ^39*c
  linear_combination τ^32*hc

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
