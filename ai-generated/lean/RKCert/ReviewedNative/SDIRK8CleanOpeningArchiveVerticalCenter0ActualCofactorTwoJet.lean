module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0CandidateCofactorTwoJet
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0FirstCongruence
import Mathlib.Algebra.Ring.Divisibility.Basic

@[expose] public section

/-! The actual diagonal is a root of the gate at the actual opposite
opening; the formal reciprocal candidate only has the cubic gate
defect proved from its two side cofactors. The shared residue and the
centered unit derivative authorize the divided-difference cancellation.
No unit or first nonzero value is asserted for the divided cofactor. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Euler
open Polynomial
open VerticalCenter0TwoJet
open VerticalCenter0Model (centerZeroCubic)
open VerticalCenter2Model (rawGate rawGatePoly raw_gate_poly_eval raw_gate_poly_map gateOf)
open _root_.RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open _root_.RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment.PrincipalPower

variable {R : Type*} [CommRing R] [IsLocalRing R]

theorem center_zero_candidate_gate_near (g u v a : R)
    (small : IsLocalRing.residue R v=0)
    (same : IsLocalRing.residue R g=IsLocalRing.residue R a)
    (derivative : IsUnit ((rawGatePoly u (0:R)).derivative.eval a))
    (actual : rawGate g u v=0)
    (defect : v^3∣rawGate (twoJetPoint a v) u v) :
    v^3∣g-twoJetPoint a v := by
  let ρ:=IsLocalRing.residue R
  let z:=twoJetPoint a v
  have rz : ρ z=ρ a := by
    change ρ (twoJetPoint a v)=ρ a
    rw [map_two_jet_point,small]
    simp [twoJetPoint]
  have ss : ρ g=ρ z := same.trans rz.symm
  have atLiteral : ρ ((rawGatePoly u (0:R)).derivative.eval a)≠0 :=
    (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr derivative
  have compar : ρ ((rawGatePoly u v).derivative.eval z)=
      ρ ((rawGatePoly u (0:R)).derivative.eval a) := calc
    _=(rawGatePoly (ρ u) (ρ v)).derivative.eval (ρ z) := by
      rw [←eval_map_apply,←derivative_map,raw_gate_poly_map]
    _=(rawGatePoly (ρ u) (0:IsLocalRing.ResidueField R)).derivative.eval (ρ a) := by
      rw [show ρ v=0 from small,rz]
    _=_ := by rw [←eval_map_apply,←derivative_map,raw_gate_poly_map,map_zero]
  have simple : ρ ((rawGatePoly u v).derivative.eval z)≠0 := compar.trans_ne atLiteral
  exact _root_.RKResearch.Certified.ValuationFiniteJet.implicit_root_close (rawGatePoly u v)
    g z v 3 ss simple (by rwa [raw_gate_poly_eval]) (by rwa [raw_gate_poly_eval])

/-- Both moving raw cofactors inherit the puncture cube, at the
actual gate root. The exact lift and the actual diagonal are still
separate arguments. The inverse of 2 has to be supplied in the
same valuation ring; none of the coordinates is cancelled. -/
theorem center_zero_actual_raw_R01_divisible [IsDomain R] [CharZero R] (g u v a half : R)
    (inv : (2:R)*half=1)
    (small : IsLocalRing.residue R v=0)
    (same : IsLocalRing.residue R g=IsLocalRing.residue R a)
    (clean : u^2=1+2*u) (root : centerZeroCubic u a=0)
    (derivative : IsUnit ((rawGatePoly u (0:R)).derivative.eval a))
    (actual : rawGate g u v=0) :
    v^3∣g-twoJetPoint a v ∧
      v^3∣archiveRawNormalizedR g u v 0 ∧ v^3∣archiveRawNormalizedR g u v 1 := by
  let z:=twoJetPoint a v
  obtain ⟨h0,h1⟩:=center_zero_candidate_raw_R01_divisible a u v half inv clean root
  have defect : v^3∣rawGate z u v := by
    change v^3∣archiveRawNormalizedR z u v 0*archiveRawNormalizedR z u v 3-
      archiveRawNormalizedR z u v 1*archiveRawNormalizedR z u v 2
    exact dvd_sub (h0.mul_right _) (h1.mul_right _)
  have near : Near v 3 g z := center_zero_candidate_gate_near g u v a small same derivative actual defect
  let f:=jetMap v 3
  have equ : f g=f z := (near_iff_jet v 3 g z).1 near
  have transfer (i : Fin 4) (h : v^3∣archiveRawNormalizedR z u v i) :
      v^3∣archiveRawNormalizedR g u v i := by
    have hn : Near v 3 (archiveRawNormalizedR z u v i) 0 := by
      simpa only [Near,sub_zero] using h
    have hz : f (archiveRawNormalizedR z u v i)=f 0 := (near_iff_jet v 3 _ _).1 hn
    have hg : f (archiveRawNormalizedR g u v i)=f 0 := calc
      _=f (archiveRawNormalizedR z u v i) := by simp only [archive_raw_normalized_R_map,equ]
      _=_ := hz
    have v3 : Near v 3 (archiveRawNormalizedR g u v i) 0 := (near_iff_jet v 3 _ _).2 hg
    simpa only [Near,sub_zero] using v3
  exact ⟨near,transfer 0 h0,transfer 1 h1⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Euler
