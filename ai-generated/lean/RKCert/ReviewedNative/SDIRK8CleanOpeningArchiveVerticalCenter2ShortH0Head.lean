module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2ActualR0Head
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2ActualR0Head
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2FirstCongruence
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! In the already oriented residue field, cancel the simple cubic
derivative and the nonzero diagonal factors from the paid lifted
h₀ numerator. The resulting cleared deck needs no derivative read. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Pivot
open Polynomial ArchiveQ0.ExteriorPencil.ReducedDeck
open VerticalCenter2Model VerticalCenter2Cross NormalizedTable
open IntegerPolyRootReplay.QuadraticAffine

theorem oriented_center_two_diagonal_derivative {R : Type*} [CommRing R]
    (f : PointField→+*R) (x : R) (root : centerTwoCubic (559:R) x=0) :
    (rawGatePoly (559:R) (2:R)).derivative.eval x=
      821*x^6*(centerTwoPoly (559:R)).derivative.eval x*semRead (f.comp orientedBase) x actualH2 := by
  let e : Base→+*R := f.comp orientedBase
  let c : R→+*R[X] := C
  let H : R[X] := semRead (c.comp e) X actualH2
  have fact : rawGatePoly (559:R) (2:R)=C (821:R)*X^6*(centerTwoPoly (559:R)*H) := by
    simpa only [rawGatePoly,center_two_poly_literal,map_ofNat,H,c,e,RingHom.comp_assoc] using
      raw_gate_center_two_factor (c.comp f) (X:R[X])
  have ec : (evalRingHom x).comp (c.comp e)=e := by
    apply RingHom.ext
    intro z
    exact Polynomial.eval_C
  have hr : H.eval x=semRead (f.comp orientedBase) x actualH2 := by
    change H.eval x=semRead e x actualH2
    have h:=map_quadratic_read (evalRingHom x) (c.comp e) (X:R[X]) actualH2
    simpa only [Polynomial.coe_evalRingHom,Polynomial.eval_X,ec,H] using h
  rw [fact,derivative_mul,derivative_mul (f:=centerTwoPoly (559:R)) (g:=H)]
  simp only [Polynomial.eval_add,Polynomial.eval_mul,center_two_poly_eval,root,zero_mul,
    mul_zero,zero_add,add_zero,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,hr]
  ring

theorem oriented_short_H0_identity {F : Type*} [Field F] (f : PointField→+*F) (x h : F)
    (ng : x≠0) (root : centerTwoCubic (559:F) x=0)
    (paid : (rawGatePoly (559:F) (2:F)).derivative.eval x*h=
      wedgeSlopeScale (559:F) x*orientedWeightedW f x) :
    semRead (f.comp orientedBase) x actualH2*h=481*x^2*orientedWeightedW f x := by
  let C':=(centerTwoPoly (559:F)).derivative.eval x
  let H:=semRead (f.comp orientedBase) x actualH2
  let S:=orientedWeightedW f x
  have dc : C'≠0 := center_two_cubic_simple f x root
  have diag : (rawGatePoly (559:F) (2:F)).derivative.eval x=821*x^6*C'*H :=
    oriented_center_two_diagonal_derivative f x root
  have commuted : (C'*x^6)*(821*H*h)=(C'*x^6)*(-((64:F)^2)*x^2*S) := by
    rw [diag] at paid
    change 821*x^6*C'*H*h=C'*(-((64:F)*x^4)^2)*S at paid
    linear_combination paid
  have h821 : (821:F)≠0 := by
    have s : IsUnit (821:PointField) := isUnit_iff_exists_inv.mpr ⟨54,by decide⟩
    simpa only [map_ofNat] using (s.map f).ne_zero
  have core := mul_left_cancel₀ (mul_ne_zero dc (pow_ne_zero 6 ng)) commuted
  have scalar : -((64:F)^2)=(821:F)*481 := by
    have h : -((64:PointField)^2)=(821:PointField)*481 := by decide
    simpa only [map_neg,map_pow,map_mul,map_ofNat] using congrArg f h
  rw [scalar] at core
  change H*h=481*x^2*S
  apply mul_left_cancel₀ h821
  linear_combination core

theorem actual_center_two_H0_cleared_residue {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]
    (f : PointField→+*IsLocalRing.ResidueField R) (u a w h : R)
    (orient : IsLocalRing.residue R u=559) (ng : IsLocalRing.residue R a≠0)
    (clean : u^2=1+2*u) (root : centerTwoCubic u a=0)
    (inverse : w*(rawGatePoly u (2:R)).derivative.eval a=1)
    (read : IsLocalRing.residue R h=
      IsLocalRing.residue R ((rawCofactorPath (rawGateSecondPath u a w) u 0).coeff 1)) :
    let ρ:=IsLocalRing.residue R
    semRead (f.comp orientedBase) (ρ a) actualH2*ρ h=
      481*(ρ a)^2*orientedWeightedW f (ρ a) := by
  let ρ:=IsLocalRing.residue R
  let F:=IsLocalRing.ResidueField R
  have ou : ρ u=(559:F) := orient
  have rh : ρ h=ρ ((rawCofactorPath (rawGateSecondPath u a w) u 0).coeff 1) := read
  have h840 : (840:R)≠0 := by
    have unit : IsUnit (840:PointField) := isUnit_iff_exists_inv.mpr ⟨502,by decide⟩
    have ne : ρ (840:R)≠0 := by simpa only [map_ofNat] using (unit.map f).ne_zero
    intro bad
    exact ne (by rw [bad,map_zero])
  have rr : centerTwoCubic (559:F) (ρ a)=0 := by
    simpa only [center_two_cubic_map,map_zero,ou] using congrArg ρ root
  have dmap : ρ ((rawGatePoly u (2:R)).derivative.eval a)=
      (rawGatePoly (559:F) (2:F)).derivative.eval (ρ a) := by
    rw [←eval_map_apply,←derivative_map,raw_gate_poly_map,map_ofNat,ou]
  have base := oriented_clean_map ρ f u clean ou
  have pay := congrArg ρ (raw_gate_path_weighted_first u a w h840 clean root inverse)
  rw [map_mul,map_mul,dmap,←rh,wedge_slope_scale_map,ou,clock_compact_weighted_map,
    base,compact_at_orientation] at pay
  exact oriented_short_H0_identity f (ρ a) (ρ h) ng rr pay

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Pivot
