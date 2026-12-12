module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2ClockVFirst
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2GateTangent
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2GateTangent
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! The weighted compact scalar is the exact numerator of the first
coefficient of the paid, literal raw-cofactor Hasse path. Neither the
tangent slope nor a diagonal derivative is read numerically. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Pivot
open Polynomial SmallProjectiveCubicCut
open ArchiveQ0.ExteriorPencil.ReducedDeck VerticalCenter2Model VerticalCenter2Cross
open IntegerPolyRootReplay.QuadraticAffine
open _root_.RKResearch.Certified.ValuationFiniteJet

variable {R : Type*} [CommRing R]

private noncomputable def rawCofactorBi (u : R) (i : Fin 4) : BiPoly R :=
  archiveRawNormalizedR (C (X:R[X])) (C (C u)) (X:(R[X])[X]) i

private noncomputable def centeredRawCofactor (u a : R) (i : Fin 4) : BiPoly R :=
  centered (rawCofactorBi u i) a (2:R)

private theorem raw_cofactor_bivar_curve (u : R) (g v : R[X]) (i : Fin 4) :
    (rawCofactorBi u i).eval₂ (compRingHom g) v=archiveRawNormalizedR g (C u) v i := by
  simpa only [rawCofactorBi,coe_eval₂RingHom,eval₂_C,eval₂_X,coe_compRingHom_apply,
    X_comp,C_comp] using archive_raw_normalized_R_map (eval₂RingHom (compRingHom g) v)
      (C (X:R[X])) (C (C u)) (X:(R[X])[X]) i

private theorem raw_cofactor_bi_at_center (u : R) (i : Fin 4) :
    (rawCofactorBi u i).eval (C (2:R))=
      archiveRawNormalizedR (X:R[X]) (C u) (C (2:R)) i := by
  simpa only [rawCofactorBi,coe_evalRingHom,eval_C,eval_X] using
    archive_raw_normalized_R_map (evalRingHom (C (2:R)))
      (C (X:R[X])) (C (C u)) (X:(R[X])[X]) i

private theorem centered_raw_cofactor_g_first (u a : R) (i : Fin 4) :
    mixedCoeff (centeredRawCofactor u a i) 1 0=literalRawG u a i := by
  rw [centeredRawCofactor,centered_mixed_hasse,hasseDeriv_zero',hasseDeriv_one',
    raw_cofactor_bi_at_center]
  have q : taylor a (archiveRawNormalizedR (X:R[X]) (C u) (C (2:R)) i)=
      archiveRawNormalizedR (diagonalX a) (C u) (2:R[X]) i := by
    rw [taylor_apply]
    simpa only [coe_compRingHom_apply,X_comp,C_comp,map_ofNat,diagonalX] using
      archive_raw_normalized_R_map (compRingHom (diagonalX a))
        (X:R[X]) (C u) (C (2:R)) i
  change (archiveRawNormalizedR (X:R[X]) (C u) (C (2:R)) i).derivative.eval a=
    (archiveRawNormalizedR (diagonalX a) (C u) (2:R[X]) i).coeff 1
  rw [←taylor_coeff_one,q]

private theorem centered_raw_cofactor_v_first (u a : R) (i : Fin 4) :
    mixedCoeff (centeredRawCofactor u a i) 0 1=literalRawV u a i := by
  have e:=bivar_curve_coeff_one (centeredRawCofactor u a i) (0:R) (0:R)
  have z : (X:R[X])*(C (0:R)+X*C (0:R))=0 := by simp
  rw [z,zero_mul,zero_add] at e
  change ((centered (rawCofactorBi u i) a (2:R)).eval₂ (compRingHom 0) X).coeff 1=_ at e
  rw [centered_bivar_curve,zero_add,raw_cofactor_bivar_curve] at e
  have v : (X:R[X])+C (2:R)=rearVPoly R := add_comm _ _
  rw [v] at e
  exact e.symm

theorem raw_cofactor_second_path_coeff_one (u a w : R) (i : Fin 4) :
    (rawCofactorPath (rawGateSecondPath u a w) u i).coeff 1=
      secondSlope (centeredRawGate u a) w*literalRawG u a i+literalRawV u a i := by
  let s:=secondSlope (centeredRawGate u a) w
  let t:=secondBend (centeredRawGate u a) w
  let d : R[X]:=X*(C s+X*C t)
  have hg : rawGateSecondPath u a w=d+C a := by
    change C a+C s*X+C t*X^2=X*(C s+X*C t)+C a
    ring
  have e : rawCofactorPath (rawGateSecondPath u a w) u i=
      (centeredRawCofactor u a i).eval₂ (compRingHom d) X := by
    rw [rawCofactorPath,hg,←raw_cofactor_bivar_curve]
    exact (centered_bivar_curve (rawCofactorBi u i) a (2:R) d).symm
  rw [e]
  change ((centeredRawCofactor u a i).eval₂ (compRingHom (X*(C s+X*C t))) X).coeff 1=_
  rw [bivar_curve_coeff_one,centered_raw_cofactor_g_first,centered_raw_cofactor_v_first]

theorem raw_gate_path_weighted_first [IsDomain R] (u a w : R)
    (h840 : (840:R)≠0) (clean : u^2=1+2*u) (root : centerTwoCubic u a=0)
    (inverse : w*(rawGatePoly u (2:R)).derivative.eval a=1) :
    (rawGatePoly u (2:R)).derivative.eval a*
        (rawCofactorPath (rawGateSecondPath u a w) u 0).coeff 1=
      wedgeSlopeScale u a*clockCompactWeighted (cleanBase u clean) a := by
  let r:=archiveRawNormalizedR a u (2:R)
  let H (i : Fin 4):=(rawCofactorPath (rawGateSecondPath u a w) u i).coeff 1
  let G (i : Fin 4):=literalRawG u a i
  let V (i : Fin 4):=literalRawV u a i
  obtain ⟨r0,r1⟩:=exact_clean_raw_R01_zero_on_cubic u a clean root
  have tangent : H 1*r 2=H 0*r 3 := center_two_gate_tangent u a w inverse r0 r1
  have d : (rawGatePoly u (2:R)).derivative.eval a=G 0*r 3-G 1*r 2 :=
    literal_diagonal_gate_D u a r0 r1
  have independent : G 0*H 1-G 1*H 0=G 0*V 1-G 1*V 0 := by
    change literalRawG u a 0*(rawCofactorPath (rawGateSecondPath u a w) u 1).coeff 1-
      literalRawG u a 1*(rawCofactorPath (rawGateSecondPath u a w) u 0).coeff 1=_
    rw [raw_cofactor_second_path_coeff_one u a w 1,raw_cofactor_second_path_coeff_one u a w 0]
    change G 0*(secondSlope (centeredRawGate u a) w*G 1+V 1)-
      G 1*(secondSlope (centeredRawGate u a) w*G 0+V 0)=_
    ring
  have root' : centerTwoCubic (cleanBase u clean baseOpening) a=0 := by
    rwa [clean_base_opening]
  have delta : r 2*(G 0*V 1-G 1*V 0)=
      wedgeSlopeScale u a*clockCompactWeighted (cleanBase u clean) a := by
    have q:=raw_projected_V_delta_weighted (cleanBase u clean) a h840 root'
    dsimp only at q
    rwa [clean_base_opening] at q
  change (rawGatePoly u (2:R)).derivative.eval a*H 0=_
  calc
    _=r 2*(G 0*H 1-G 1*H 0) := by rw [d]; linear_combination -(G 0)*tangent
    _=r 2*(G 0*V 1-G 1*V 0) := by rw [independent]
    _=_ := delta

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Pivot
