module

public import RKCert.ReviewedNative.SegreProjectedHead
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentJetCongruence
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveConstantColumns

@[expose] public section

/-! A quartic-jet congruence determines the cubic coefficient
without evaluating any dense polynomial. It is an equality in
a formal principal-power quotient, not division by an actual
valuation-ring element. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Euler
open Polynomial SmallProjectiveCubicCut SegreProjectedHead
open Moment Moment.PrincipalPower
open ArchiveQ0.ExteriorPencil.ConstantColumns (mapColumn)
open _root_.RKResearch.Certified.PolynomialRankOneConstantColumns (scale)

variable {R : Type*} [CommRing R]

private theorem coeff_three_of_cubic_jet (p q : R[X])
    (same : jetMap (X:R[X]) 4 p=jetMap (X:R[X]) 4 ((X:R[X])^3*q)) :
    p.coeff 3=q.coeff 0 := by
  obtain ⟨w,hw⟩:=(near_iff_jet (X:R[X]) 4 p ((X:R[X])^3*q)).2 same
  have e:=congrArg (fun p : R[X]=>p.coeff 3) hw
  have z : ((X:R[X])^4*w).coeff 3=0 := by
    rw [coeff_X_pow_mul',ite_eq_right (by decide : ¬ (4:ℕ)≤3)]
  have shift : ((X:R[X])^3*q).coeff 3=q.coeff 0 := by
    simpa only [Nat.zero_add] using coeff_X_pow_mul q 3 0
  rw [coeff_sub,shift,z] at e
  exact sub_eq_zero.mp e

theorem headCoeff_from_quartic_jet (p q : Segre.Col R[X])
    (same : mapColumn (jetMap (X:R[X]) 4) p=
      mapColumn (jetMap (X:R[X]) 4) (scale ((X:R[X])^3) q)) :
    headCoeff p 3=headCoeff q 0 := by
  rcases p with ⟨a,b,c⟩
  rcases q with ⟨u,v,w⟩
  have first := coeff_three_of_cubic_jet a u (congrArg Segre.Col.a same)
  have second := coeff_three_of_cubic_jet b v (congrArg Segre.Col.b same)
  have third := coeff_three_of_cubic_jet c w (congrArg Segre.Col.c same)
  simp only [headCoeff,first,second,third]

theorem headCoeff_zero_eq_column_eval (p : Segre.Col R[X]) :
    headCoeff p 0=mapColumn (evalRingHom (0:R)) p := by
  simp only [headCoeff,mapColumn,coe_evalRingHom,coeff_zero_eq_eval_zero]

theorem headCoeff_scale_const (s : R) (p : Segre.Col R[X]) (n : ℕ) :
    headCoeff (scale (C s) p) n=scale s (headCoeff p n) := by
  simp only [headCoeff,scale,coeff_C_mul]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Euler
