module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0FirstCongruence
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2GateHasse
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! Second-order Hasse transport with literal opposite center zero.
The formal variable is X; only its evaluation at eta=iV is near
the embedded original diagonal. No head unit or coefficient
of a normalized marked pair is asserted by this file. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Model
open Polynomial _root_.RKResearch.Certified.ValuationFiniteJet
open VerticalCenter2Model (rawGate raw_gate_map rawGateBi raw_gate_bi_eval rawGatePoly
  raw_gate_poly_eval orientedBase residue1031Hom)
open IntegerPolyRootReplay.QuadraticAffine

variable {R : Type*} [CommRing R]

private theorem raw_zero_bi_at_center (u : R) :
    (rawGateBi u).eval (C (0:R))=rawGatePoly u (0:R) := by
  simpa only [rawGateBi,rawGatePoly,coe_evalRingHom,eval_C,eval_X] using
    raw_gate_map (evalRingHom (C (0:R))) (C (X:R[X])) (C (C u)) (X:(R[X])[X])

noncomputable def centeredZeroRawGate (u a : R) : BiPoly R :=
  centered (rawGateBi u) a (0:R)

theorem centered_zero_raw_gate_eval (u a x y : R) :
    (centeredZeroRawGate u a).eval₂ (evalRingHom x) y=rawGate (x+a) u y := by
  rw [centeredZeroRawGate,centered_eval₂,raw_gate_bi_eval,add_zero]

theorem centered_zero_raw_gate_constant (u a : R) :
    mixedCoeff (centeredZeroRawGate u a) 0 0=rawGate a u (0:R) := by
  rw [centeredZeroRawGate,centered_mixed_hasse,hasseDeriv_zero',hasseDeriv_zero',
    raw_zero_bi_at_center,raw_gate_poly_eval]

theorem centered_zero_raw_gate_first (u a : R) :
    mixedCoeff (centeredZeroRawGate u a) 1 0=(rawGatePoly u (0:R)).derivative.eval a := by
  rw [centeredZeroRawGate,centered_mixed_hasse,hasseDeriv_zero',hasseDeriv_one',raw_zero_bi_at_center]

noncomputable def rawGateZeroSecondPath (u a w : R) : R[X] :=
  C a+C (secondSlope (centeredZeroRawGate u a) w)*X+
    C (secondBend (centeredZeroRawGate u a) w)*X^2

theorem raw_gate_zero_second_path_eval (u a w x : R) :
    (rawGateZeroSecondPath u a w).eval x=
      a+x*secondSlope (centeredZeroRawGate u a) w+x^2*secondBend (centeredZeroRawGate u a) w := by
  simp only [rawGateZeroSecondPath,eval_add,eval_mul,eval_pow,eval_C,eval_X]
  ring

theorem raw_gate_zero_second_path_constant (u a w : R) :
    (rawGateZeroSecondPath u a w).eval 0=a := by
  rw [raw_gate_zero_second_path_eval]
  ring

theorem raw_gate_center_zero_second_order_of_first [IsDomain R] (g u v a w : R)
    (puncture : v≠0) (first : v∣g-a)
    (actual : rawGate g u v=0) (literal : rawGate a u (0:R)=0)
    (inverse : w*(rawGatePoly u (0:R)).derivative.eval a=1) :
    v^3∣g-(rawGateZeroSecondPath u a w).eval v := by
  let P:=centeredZeroRawGate u a
  obtain ⟨d,hd⟩:=first
  have diag : g=v*d+a := by linear_combination hd
  have atActual : P.eval₂ (evalRingHom (v*d)) v=0 := by
    change (centeredZeroRawGate u a).eval₂ (evalRingHom (v*d)) v=0
    rw [centered_zero_raw_gate_eval,←diag]
    exact actual
  have atCenter : mixedCoeff P 0 0=0 := (centered_zero_raw_gate_constant u a).trans literal
  have iw : w*mixedCoeff P 1 0=1 := by
    change w*mixedCoeff (centeredZeroRawGate u a) 1 0=1
    rwa [centered_zero_raw_gate_first]
  obtain ⟨k,hk⟩:=bivariate_second_order P v d w puncture atCenter atActual iw
  refine ⟨k,?_⟩
  rw [raw_gate_zero_second_path_eval,diag]
  change (v*d+a)-(a+v*secondSlope P w+v^2*secondBend P w)=v^3*k
  linear_combination hk

theorem extend_center_zero_gate_second_order {K : Type*} [Field K] [CharZero K]
    (T : ValuationSubring K) (G U V : T) (hp : (1031:IsLocalRing.ResidueField T)=0)
    (orient : IsLocalRing.residue T U=559) (center : IsLocalRing.residue T V=0)
    (ng : IsLocalRing.residue T G≠0) (clean : U^2=1+2*U)
    (root : centerZeroCubic (559:IsLocalRing.ResidueField T) (IsLocalRing.residue T G)=0)
    (live : semRead ((residue1031Hom T hp).comp orientedBase) (IsLocalRing.residue T G) actualH0≠0)
    (actual : rawGate G U V=0) (puncture : V≠0) :
    ∃ (W : ValuationSubring (AlgebraicClosure K)) (i : T→+*W)
      (j : IsLocalRing.ResidueField T→+*IsLocalRing.ResidueField W) (a w : W),
      W.subtype.comp i=(algebraMap K (AlgebraicClosure K)).comp T.subtype ∧
      (IsLocalRing.residue W).comp i=j.comp (IsLocalRing.residue T) ∧
      centerZeroCubic (i U) a=0 ∧ IsLocalRing.residue W a=IsLocalRing.residue W (i G) ∧
      i V∣i G-a ∧ w*(rawGatePoly (i U) (0:W)).derivative.eval a=1 ∧
      (i V)^3∣i G-(rawGateZeroSecondPath (i U) a w).eval (i V) := by
  obtain ⟨W,i,j,a,inside,reduce,cubic,same,du,first⟩:=
    extend_center_zero_gate_near T G U V hp orient center ng clean root live actual
  obtain ⟨w,iw⟩:=isUnit_iff_exists_inv'.mp du
  have injective : Function.Injective (W.subtype.comp i) := by
    rw [inside]
    exact (algebraMap K (AlgebraicClosure K)).injective.comp (fun x y h=>Subtype.ext h)
  have ηlive : i V≠0 := by
    intro bad
    apply puncture
    apply injective
    simp only [RingHom.comp_apply,bad,map_zero]
  have actual' : rawGate (i G) (i U) (i V)=0 := by
    simpa only [raw_gate_map,map_zero] using congrArg i actual
  have cu : (i U)^2=1+2*i U := by
    simpa only [map_pow,map_add,map_one,map_mul,map_ofNat] using congrArg i clean
  have z : rawGate a (i U) (0:W)=0 := by
    rw [raw_gate_center_zero_clean_factor a (i U) cu,cubic,zero_mul,mul_zero]
  exact ⟨W,i,j,a,w,inside,reduce,cubic,same,first,iw,
    raw_gate_center_zero_second_order_of_first (i G) (i U) (i V) a w ηlive first actual' z iw⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Model
