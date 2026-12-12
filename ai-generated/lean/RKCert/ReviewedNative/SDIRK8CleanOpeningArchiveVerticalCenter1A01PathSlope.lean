module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1GateHasse
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1A01OrientedUnit
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2GateTangent
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! Use the graded exact A01 read only at the fixed cubic lift.
The nonzero coefficient proved here is the solved first slope;
the embedded moving diagonal is compared by an actual gate congruence. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Model
open Polynomial _root_.RKResearch.Certified.ValuationFiniteJet
open VerticalHistorical (centerOneA01 center_one_raw_rear_taylor center_one_A01_eq_raw_rear_derivative)
open VerticalCenter2Model (rawGate rawGateBi rawGatePoly bivar_curve_coeff_one
  centered_bivar_curve raw_gate_bivar_curve)

variable {R : Type*} [CommRing R]

theorem centered_one_raw_gate_rear_first (u a : R) :
    mixedCoeff (centeredOneRawGate u a) 0 1=a^6*centerOneA01 a u := by
  have e:=bivar_curve_coeff_one (centeredOneRawGate u a) (0:R) (0:R)
  have z : (X:R[X])*(C (0:R)+X*C (0:R))=0 := by simp
  rw [z,zero_mul,zero_add] at e
  change ((centered (rawGateBi u) a (1:R)).eval₂ (compRingHom 0) X).coeff 1=_ at e
  rw [centered_bivar_curve,zero_add,raw_gate_bivar_curve] at e
  calc
    _=(rawGate (C a) (C u) (X+C (1:R))).coeff 1 := e.symm
    _=a^6*centerOneA01 a u := by
      rw [←center_one_raw_rear_taylor,taylor_coeff_one,←center_one_A01_eq_raw_rear_derivative]

theorem center_one_gate_slope_formula (u a w : R) :
    secondSlope (centeredOneRawGate u a) w=-(w*(a^6*centerOneA01 a u)) := by
  unfold secondSlope
  rw [centered_one_raw_gate_rear_first,neg_mul]

theorem center_one_gate_slope_unit (u a w : R)
    (aUnit : IsUnit a) (rearUnit : IsUnit (centerOneA01 a u))
    (inverse : w*(rawGatePoly u (1:R)).derivative.eval a=1) :
    IsUnit (secondSlope (centeredOneRawGate u a) w) := by
  have wUnit : IsUnit w := isUnit_iff_exists_inv.mpr ⟨_,inverse⟩
  have sign : IsUnit (-1:R) := isUnit_iff_exists_inv.mpr ⟨-1,by ring⟩
  rw [center_one_gate_slope_formula]
  simpa only [neg_one_mul] using sign.mul (wUnit.mul ((aUnit.pow 6).mul rearUnit))

theorem center_one_path_first_order_exact [IsDomain R] [IsLocalRing R] (g u v a w : R)
    (puncture : v-1≠0) (small : IsLocalRing.residue R (v-1)=0)
    (slopeUnit : IsUnit (secondSlope (centeredOneRawGate u a) w))
    (near : (v-1)^3∣g-(rawGateOneSecondPath u a w).eval (v-1)) :
    ((v-1)^2∣g-(a+(v-1)*secondSlope (centeredOneRawGate u a) w)) ∧
      ¬ ((v-1)^2∣g-a) := by
  let η:=v-1
  let s:=secondSlope (centeredOneRawGate u a) w
  let b:=secondBend (centeredOneRawGate u a) w
  obtain ⟨q,hq⟩:=near
  rw [raw_gate_one_second_path_eval] at hq
  change g-(a+η*s+η^2*b)=η^3*q at hq
  constructor
  · change η^2∣g-(a+η*s)
    refine ⟨b+η*q,?_⟩
    linear_combination hq
  · intro div
    obtain ⟨d,hd⟩:=div
    change g-a=η^2*d at hd
    have eq : s=η*(d-b-η*q) := by
      apply mul_left_cancel₀ puncture
      linear_combination hd-hq
    have live : IsLocalRing.residue R s≠0 :=
      (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr slopeUnit
    apply live
    rw [eq,map_mul,show IsLocalRing.residue R η=0 from small,zero_mul]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Model
