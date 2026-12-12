module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1ParameterMinorProduct
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentTruncatedObstruction
import Mathlib.Tactic.Ring

@[expose] public section

/-! Read the actual omitted-row-three product along a formal
weighted path. Neither the cofactor nor the selected minor is
cancelled. The leading order-26 certificate remains an input. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
open Polynomial
open Moment (eval₂_prefix_near leading_near_impossible)
open Moment.PrincipalPower

variable {R S : Type*} [CommRing R] [CommRing S]

def centerOnePuncturedProduct (g u v : R) : R :=
  archiveRawNormalizedR g u v 0*archiveCenterMinor 1 g u v ((3:Fin 4).succAbove)

theorem center_one_punctured_product_map (f : R→+*S) (g u v : R) :
    f (centerOnePuncturedProduct g u v)=centerOnePuncturedProduct (f g) (f u) (f v) := by
  simp only [centerOnePuncturedProduct,map_mul,archive_raw_normalized_R_map,archive_center_minor_map]

noncomputable def centerOneWeightedProductPath (a d u : R) (Z : R[X]) : R[X] :=
  centerOnePuncturedProduct (C a+C d*Z) (C u) (C (1:R)+C (d^2)*X)

theorem center_one_weighted_product_path_eval (a d u x : R) (Z : R[X]) :
    (centerOneWeightedProductPath a d u Z).eval x=
      centerOnePuncturedProduct (a+d*Z.eval x) u (1+d^2*x) := by
  have e:=center_one_punctured_product_map (evalRingHom x)
    (C a+C d*Z) (C u) (C (1:R)+C (d^2)*X)
  simpa only [centerOneWeightedProductPath,coe_evalRingHom,eval_add,eval_mul,eval_C,eval_X] using e

theorem center_one_weighted_product_at_actual_parameter (a d w u v : R) (Z : R[X])
    (inverse : w*d=1) :
    (centerOneWeightedProductPath a d u Z).eval (w^2*(v-1))=
      centerOnePuncturedProduct (a+d*Z.eval (w^2*(v-1))) u v := by
  have dw : d*w=1 := by rw [mul_comm,inverse]
  have read : 1+d^2*(w^2*(v-1))=v := by
    rw [←mul_assoc,←mul_pow,dw,one_pow,one_mul]
    ring
  rw [center_one_weighted_product_path_eval,read]

/-- Both the exact coefficient prefix and the paid weighted
actual-to-formal error through order 27 are required. This cannot
be used with a first-power or an unsigned residue approximation. -/
theorem center_one_punctured_product_obstruction [IsDomain R]
    (ρ : R→+*S) (g a d w u v h : R) (Z : R[X])
    (inverse : w*d=1) (puncture : v-1≠0) (small : ρ (v-1)=0)
    (zero : centerOnePuncturedProduct g u v=0) (live : ρ h≠0)
    (near : Near (w^2*(v-1)) 27 (centerOnePuncturedProduct g u v)
      ((centerOneWeightedProductPath a d u Z).eval (w^2*(v-1))))
    (coeff : ∀ i<27,(centerOneWeightedProductPath a d u Z-C h*X^26).coeff i=0) : False := by
  let τ:=w^2*(v-1)
  let P:=centerOneWeightedProductPath a d u Z
  have wn : w≠0 := (isUnit_iff_exists_inv.mpr ⟨d,inverse⟩ : IsUnit w).ne_zero
  have tn : τ≠0 := mul_ne_zero (pow_ne_zero 2 wn) puncture
  have ts : ρ τ=0 := by simp only [τ,map_mul,small,mul_zero]
  have fit : Near τ 27 (P.eval τ) (τ^26*h) := by
    have read:=eval₂_prefix_near (RingHom.id R) τ 27 P (C h*X^26) coeff
    simpa only [eval₂_id,eval_mul,eval_C,eval_pow,eval_X,mul_comm h] using read
  have paid : Near τ 27 (centerOnePuncturedProduct g u v) (τ^26*h) :=
    near_trans near fit
  rw [zero] at paid
  exact leading_near_impossible ρ τ h 26 tn ts live (near_symm paid)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
