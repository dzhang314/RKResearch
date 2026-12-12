module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0GateHasse
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2GateTangent
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2GateTangent
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! The first formal cofactors along the actual center-zero Hasse path.
The cleared head is independent of the quadratic bend and the solved
slope. This file neither evaluates a partial nor proves its unit. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Model
open Polynomial _root_.RKResearch.Certified.ValuationFiniteJet
open VerticalCenter2Model (rawGate raw_gate_map rawGateBi rawGatePoly
  bivar_curve_coeff_one centered_bivar_curve raw_gate_bivar_curve)
open ArchiveQ0.ExteriorPencil.ReducedDeck

variable {R : Type*} [CommRing R]

noncomputable def rawZeroCofactorPath (G : R[X]) (u : R) (i : Fin 4) : R[X] :=
  archiveRawNormalizedR G (C u) X i

theorem raw_zero_cofactor_path_eval (G : R[X]) (u x : R) (i : Fin 4) :
    (rawZeroCofactorPath G u i).eval x=archiveRawNormalizedR (G.eval x) u x i := by
  simpa only [rawZeroCofactorPath,coe_evalRingHom,eval_C,eval_X] using
    archive_raw_normalized_R_map (evalRingHom x) G (C u) (X:R[X]) i

theorem raw_zero_cofactor_path_constant (G : R[X]) (u : R) (i : Fin 4) :
    (rawZeroCofactorPath G u i).coeff 0=archiveRawNormalizedR (G.eval 0) u (0:R) i := by
  rw [coeff_zero_eq_eval_zero,raw_zero_cofactor_path_eval]

noncomputable def literalZeroRawG (u a : R) (i : Fin 4) : R :=
  (archiveRawNormalizedR (X+C a) (C u) (0:R[X]) i).coeff 1

noncomputable def literalZeroRawV (u a : R) (i : Fin 4) : R :=
  (archiveRawNormalizedR (C a) (C u) (X:R[X]) i).coeff 1

private noncomputable def rawZeroCofactorBi (u : R) (i : Fin 4) : BiPoly R :=
  archiveRawNormalizedR (C (X:R[X])) (C (C u)) (X:(R[X])[X]) i

private noncomputable def centeredZeroCofactor (u a : R) (i : Fin 4) : BiPoly R :=
  centered (rawZeroCofactorBi u i) a (0:R)

private theorem raw_zero_cofactor_bivar_curve (u : R) (g v : R[X]) (i : Fin 4) :
    (rawZeroCofactorBi u i).eval₂ (compRingHom g) v=archiveRawNormalizedR g (C u) v i := by
  simpa only [rawZeroCofactorBi,coe_eval₂RingHom,eval₂_C,eval₂_X,coe_compRingHom_apply,
    X_comp,C_comp] using archive_raw_normalized_R_map (eval₂RingHom (compRingHom g) v)
      (C (X:R[X])) (C (C u)) (X:(R[X])[X]) i

private theorem raw_zero_cofactor_bi_at_center (u : R) (i : Fin 4) :
    (rawZeroCofactorBi u i).eval (C (0:R))=
      archiveRawNormalizedR (X:R[X]) (C u) (C (0:R)) i := by
  simpa only [rawZeroCofactorBi,coe_evalRingHom,eval_C,eval_X] using
    archive_raw_normalized_R_map (evalRingHom (C (0:R)))
      (C (X:R[X])) (C (C u)) (X:(R[X])[X]) i

private theorem centered_zero_cofactor_g_first (u a : R) (i : Fin 4) :
    mixedCoeff (centeredZeroCofactor u a i) 1 0=literalZeroRawG u a i := by
  rw [centeredZeroCofactor,centered_mixed_hasse,hasseDeriv_zero',hasseDeriv_one',
    raw_zero_cofactor_bi_at_center]
  let P : R[X]:=archiveRawNormalizedR (X:R[X]) (C u) (C (0:R)) i
  let f : R[X]→+*R[X]:=compRingHom (X+C a)
  have hx : f (X:R[X])=X+C a := X_comp
  have hu : f (C u)=C u := C_comp
  have hz : f (C (0:R))=0 := by rw [C_0,map_zero]
  have q : f P=archiveRawNormalizedR (X+C a) (C u) (0:R[X]) i :=
    calc
      _=archiveRawNormalizedR (f (X:R[X])) (f (C u)) (f (C (0:R))) i :=
        archive_raw_normalized_R_map f (X:R[X]) (C u) (C (0:R)) i
      _=_ := by rw [hx,hu,hz]
  change P.derivative.eval a=literalZeroRawG u a i
  exact (taylor_coeff_one a P).symm.trans (congrArg (fun p : R[X]=>p.coeff 1) q)

private theorem centered_zero_cofactor_v_first (u a : R) (i : Fin 4) :
    mixedCoeff (centeredZeroCofactor u a i) 0 1=literalZeroRawV u a i := by
  have e:=bivar_curve_coeff_one (centeredZeroCofactor u a i) (0:R) (0:R)
  have z : (X:R[X])*(C (0:R)+X*C (0:R))=0 := by simp
  rw [z,zero_mul,zero_add] at e
  change ((centered (rawZeroCofactorBi u i) a (0:R)).eval₂ (compRingHom 0) X).coeff 1=_ at e
  rw [centered_bivar_curve,zero_add,C_0,add_zero,raw_zero_cofactor_bivar_curve] at e
  exact e.symm

private theorem raw_gate_zero_path_shape (u a w : R) :
    rawGateZeroSecondPath u a w=
      X*(C (secondSlope (centeredZeroRawGate u a) w)+
        X*C (secondBend (centeredZeroRawGate u a) w))+C a := by
  unfold rawGateZeroSecondPath
  ring

theorem raw_zero_cofactor_second_path_coeff_one (u a w : R) (i : Fin 4) :
    (rawZeroCofactorPath (rawGateZeroSecondPath u a w) u i).coeff 1=
      secondSlope (centeredZeroRawGate u a) w*literalZeroRawG u a i+literalZeroRawV u a i := by
  let s:=secondSlope (centeredZeroRawGate u a) w
  let t:=secondBend (centeredZeroRawGate u a) w
  let d : R[X]:=X*(C s+X*C t)
  have hg : rawGateZeroSecondPath u a w=d+C a := raw_gate_zero_path_shape u a w
  have e : rawZeroCofactorPath (rawGateZeroSecondPath u a w) u i=
      (centeredZeroCofactor u a i).eval₂ (compRingHom d) X := by
    rw [rawZeroCofactorPath,hg,←raw_zero_cofactor_bivar_curve]
    simpa only [centeredZeroCofactor,C_0,add_zero] using
      (centered_bivar_curve (rawZeroCofactorBi u i) a (0:R) d).symm
  rw [e]
  change ((centeredZeroCofactor u a i).eval₂ (compRingHom (X*(C s+X*C t))) X).coeff 1=_
  rw [bivar_curve_coeff_one,centered_zero_cofactor_g_first,centered_zero_cofactor_v_first]

private theorem raw_gate_zero_path_first_coefficient (u a w : R)
    (inverse : w*(rawGatePoly u (0:R)).derivative.eval a=1) :
    (rawGate (rawGateZeroSecondPath u a w) (C u) (X:R[X])).coeff 1=0 := by
  let E:=centeredZeroRawGate u a
  let s:=secondSlope E w
  let t:=secondBend E w
  let d : R[X]:=X*(C s+X*C t)
  have hg : rawGateZeroSecondPath u a w=d+C a := raw_gate_zero_path_shape u a w
  have e : rawGate (rawGateZeroSecondPath u a w) (C u) (X:R[X])=
      E.eval₂ (compRingHom d) X := by
    rw [hg,←raw_gate_bivar_curve]
    simpa only [E,centeredZeroRawGate,C_0,add_zero] using
      (centered_bivar_curve (rawGateBi u) a (0:R) d).symm
  have iw : w*mixedCoeff E 1 0=1 := by
    change w*mixedCoeff (centeredZeroRawGate u a) 1 0=1
    rwa [centered_zero_raw_gate_first]
  rw [e]
  change (E.eval₂ (compRingHom (X*(C s+X*C t))) X).coeff 1=0
  rw [bivar_curve_coeff_one]
  change (-w*mixedCoeff E 0 1)*mixedCoeff E 1 0+mixedCoeff E 0 1=0
  linear_combination -(mixedCoeff E 0 1)*iw

theorem center_zero_gate_tangent (u a w : R)
    (inverse : w*(rawGatePoly u (0:R)).derivative.eval a=1)
    (z0 : archiveRawNormalizedR a u (0:R) 0=0)
    (z1 : archiveRawNormalizedR a u (0:R) 1=0) :
    let r:=rawZeroCofactorPath (rawGateZeroSecondPath u a w) u
    (r 1).coeff 1*archiveRawNormalizedR a u (0:R) 2=
      (r 0).coeff 1*archiveRawNormalizedR a u (0:R) 3 := by
  let G:=rawGateZeroSecondPath u a w
  let r:=rawZeroCofactorPath G u
  have e:=raw_gate_zero_path_first_coefficient u a w inverse
  change (r 0*r 3-r 1*r 2).coeff 1=0 at e
  have h (i : Fin 4) : (r i).coeff 0=archiveRawNormalizedR a u (0:R) i := by
    change (rawZeroCofactorPath G u i).coeff 0=_
    rw [raw_zero_cofactor_path_constant]
    simp only [G,raw_gate_zero_second_path_constant]
  simp only [coeff_sub,mul_coeff_one,h,z0,z1,zero_mul,zero_add] at e
  exact (sub_eq_zero.mp e).symm

private theorem literal_zero_diagonal_raw_const (u a : R) (i : Fin 4) :
    (archiveRawNormalizedR (X+C a) (C u) (0:R[X]) i).coeff 0=
      archiveRawNormalizedR a u (0:R) i := by
  rw [coeff_zero_eq_eval_zero]
  let e : R[X]→+*R := evalRingHom 0
  have ga : e (X+C a)=a := by
    change ((X:R[X])+C a).eval 0=a
    rw [eval_add,eval_X,eval_C,zero_add]
  have ua : e (C u)=u := eval_C
  change e (archiveRawNormalizedR (X+C a) (C u) (0:R[X]) i)=_
  rw [archive_raw_normalized_R_map,ga,ua,map_zero]

theorem literal_zero_diagonal_gate_D (u a : R)
    (z0 : archiveRawNormalizedR a u (0:R) 0=0)
    (z1 : archiveRawNormalizedR a u (0:R) 1=0) :
    (rawGatePoly u (0:R)).derivative.eval a=
      literalZeroRawG u a 0*archiveRawNormalizedR a u (0:R) 3-
        literalZeroRawG u a 1*archiveRawNormalizedR a u (0:R) 2 := by
  let G : R[X]:=X+C a
  let e : R[X]→+*R[X] := compRingHom G
  have gx : e (X:R[X])=G := X_comp
  have gu : e (C u)=C u := C_comp
  have gv : e (C (0:R))=(0:R[X]) := by rw [C_0,map_zero]
  have t : rawGate G (C u) (0:R[X])=taylor a (rawGatePoly u (0:R)) := by
    rw [taylor_apply,rawGatePoly]
    change rawGate G (C u) (0:R[X])=e (rawGate (X:R[X]) (C u) (C (0:R)))
    rw [raw_gate_map e,gx,gu,gv]
  rw [←taylor_coeff_one,←t]
  let p : Fin 4→R[X] := fun i=>archiveRawNormalizedR G (C u) (0:R[X]) i
  let r : Fin 4→R := fun i=>archiveRawNormalizedR a u (0:R) i
  have h (i : Fin 4) : (p i).coeff 0=r i := literal_zero_diagonal_raw_const u a i
  have n0 : r 0=0 := z0
  have n1 : r 1=0 := z1
  change (p 0*p 3-p 1*p 2).coeff 1=(p 0).coeff 1*r 3-(p 1).coeff 1*r 2
  simp only [coeff_sub,mul_coeff_one,h,n0,n1,zero_mul,zero_add]

/-- The first coefficient of the actual formal cofactor, multiplied
by the paid diagonal gate derivative, is a slope-free numerator. -/
theorem raw_gate_zero_path_cleared_head (u a w : R)
    (inverse : w*(rawGatePoly u (0:R)).derivative.eval a=1)
    (z0 : archiveRawNormalizedR a u (0:R) 0=0)
    (z1 : archiveRawNormalizedR a u (0:R) 1=0) :
    (rawGatePoly u (0:R)).derivative.eval a*
        (rawZeroCofactorPath (rawGateZeroSecondPath u a w) u 0).coeff 1=
      archiveRawNormalizedR a u (0:R) 2*
        (literalZeroRawG u a 0*literalZeroRawV u a 1-
          literalZeroRawG u a 1*literalZeroRawV u a 0) := by
  let r:=archiveRawNormalizedR a u (0:R)
  let H (i : Fin 4):=(rawZeroCofactorPath (rawGateZeroSecondPath u a w) u i).coeff 1
  let G (i : Fin 4):=literalZeroRawG u a i
  let V (i : Fin 4):=literalZeroRawV u a i
  have tangent : H 1*r 2=H 0*r 3 := center_zero_gate_tangent u a w inverse z0 z1
  have d : (rawGatePoly u (0:R)).derivative.eval a=G 0*r 3-G 1*r 2 :=
    literal_zero_diagonal_gate_D u a z0 z1
  have independent : G 0*H 1-G 1*H 0=G 0*V 1-G 1*V 0 := by
    change literalZeroRawG u a 0*(rawZeroCofactorPath (rawGateZeroSecondPath u a w) u 1).coeff 1-
      literalZeroRawG u a 1*(rawZeroCofactorPath (rawGateZeroSecondPath u a w) u 0).coeff 1=_
    rw [raw_zero_cofactor_second_path_coeff_one u a w 1,raw_zero_cofactor_second_path_coeff_one u a w 0]
    change G 0*(secondSlope (centeredZeroRawGate u a) w*G 1+V 1)-
      G 1*(secondSlope (centeredZeroRawGate u a) w*G 0+V 0)=_
    ring
  change (rawGatePoly u (0:R)).derivative.eval a*H 0=r 2*(G 0*V 1-G 1*V 0)
  calc
    _=r 2*(G 0*H 1-G 1*H 0) := by rw [d]; linear_combination -(G 0)*tangent
    _=_ := by rw [independent]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Model
