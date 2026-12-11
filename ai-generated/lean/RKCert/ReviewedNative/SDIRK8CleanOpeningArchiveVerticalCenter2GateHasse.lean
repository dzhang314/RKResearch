module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2FirstCongruence
public import RKCert.ReviewedNative.ValuationBivariateSecondHasse
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! The generic two-variable Hasse congruence applied to the literal
raw gate. No coefficient tape is evaluated. The same compatible
valued closure and exact center-two cubic lift are retained. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Model
open Polynomial _root_.RKResearch.Certified.ValuationFiniteJet
open IntegerPolyRootReplay.QuadraticAffine

variable {R : Type*} [CommRing R]

/-- The inner variable is g and the outer variable is the opposite
opening. The actual clean opening u is held constant in both. -/
noncomputable def rawGateBi (u : R) : BiPoly R :=
  rawGate (C (X:R[X])) (C (C u)) (X:(R[X])[X])

theorem raw_gate_bi_eval (u x y : R) :
    (rawGateBi u).eval₂ (evalRingHom x) y=rawGate x u y := by
  simpa only [rawGateBi,coe_eval₂RingHom,eval₂_C,eval₂_X,coe_evalRingHom,eval_X,eval_C]
    using raw_gate_map (eval₂RingHom (evalRingHom x) y) (C (X:R[X])) (C (C u))
      (X:(R[X])[X])

private theorem raw_gate_bi_at_center (u : R) :
    (rawGateBi u).eval (C (2:R))=rawGatePoly u (2:R) := by
  simpa only [rawGateBi,rawGatePoly,coe_evalRingHom,eval_C,eval_X] using
    raw_gate_map (evalRingHom (C (2:R))) (C (X:R[X])) (C (C u)) (X:(R[X])[X])

noncomputable def centeredRawGate (u a : R) : BiPoly R :=
  centered (rawGateBi u) a (2:R)

theorem centered_raw_gate_eval (u a x y : R) :
    (centeredRawGate u a).eval₂ (evalRingHom x) y=rawGate (x+a) u (y+2) := by
  rw [centeredRawGate,centered_eval₂,raw_gate_bi_eval]

theorem centered_raw_gate_constant (u a : R) :
    mixedCoeff (centeredRawGate u a) 0 0=rawGate a u (2:R) := by
  rw [centeredRawGate,centered_mixed_hasse,hasseDeriv_zero',hasseDeriv_zero',
    raw_gate_bi_at_center,raw_gate_poly_eval]

theorem centered_raw_gate_first (u a : R) :
    mixedCoeff (centeredRawGate u a) 1 0=(rawGatePoly u (2:R)).derivative.eval a := by
  rw [centeredRawGate,centered_mixed_hasse,hasseDeriv_zero',hasseDeriv_one',
    raw_gate_bi_at_center]

/-- The formal diagonal path. Evaluation at eta gives the second
principal-power approximation; X is not the actual eta. -/
noncomputable def rawGateSecondPath (u a w : R) : R[X] :=
  C a+C (secondSlope (centeredRawGate u a) w)*X+
    C (secondBend (centeredRawGate u a) w)*X^2

theorem raw_gate_second_path_eval (u a w x : R) :
    (rawGateSecondPath u a w).eval x=
      a+x*secondSlope (centeredRawGate u a) w+x^2*secondBend (centeredRawGate u a) w := by
  simp only [rawGateSecondPath,eval_add,eval_mul,eval_pow,eval_C,eval_X]
  ring

theorem raw_gate_second_path_constant (u a w : R) : (rawGateSecondPath u a w).eval 0=a := by
  rw [raw_gate_second_path_eval]
  ring

theorem raw_gate_second_order_of_first [IsDomain R] (g u v a w : R)
    (puncture : v-2≠0) (first : v-2∣g-a)
    (actual : rawGate g u v=0) (literal : rawGate a u (2:R)=0)
    (inverse : w*(rawGatePoly u (2:R)).derivative.eval a=1) :
    (v-2)^3∣g-(rawGateSecondPath u a w).eval (v-2) := by
  let η:=v-2
  let P:=centeredRawGate u a
  obtain ⟨d,hd⟩:=first
  have diag : g=η*d+a := by
    change g-a=η*d at hd
    linear_combination hd
  have opp : η+2=v := by
    dsimp only [η]
    ring
  have atActual : P.eval₂ (evalRingHom (η*d)) η=0 := by
    change (centeredRawGate u a).eval₂ (evalRingHom (η*d)) η=0
    rw [centered_raw_gate_eval,←diag,opp]
    exact actual
  have atCenter : mixedCoeff P 0 0=0 := (centered_raw_gate_constant u a).trans literal
  have iw : w*mixedCoeff P 1 0=1 := by
    change w*mixedCoeff (centeredRawGate u a) 1 0=1
    rwa [centered_raw_gate_first]
  obtain ⟨k,hk⟩:=bivariate_second_order P η d w puncture atCenter atActual iw
  refine ⟨k,?_⟩
  rw [raw_gate_second_path_eval,diag]
  change (η*d+a)-(a+η*secondSlope P w+η^2*secondBend P w)=η^3*k
  linear_combination hk

/-- The first-power bridge supplies the compatible place and the exact
cubic lift. Puncture is used only to cancel an already established
principal factor in the second-order congruence. -/
theorem extend_center_two_gate_second_order {K : Type*} [Field K] [CharZero K]
    (T : ValuationSubring K) (G U V : T) (hp : (1031:IsLocalRing.ResidueField T)=0)
    (orient : IsLocalRing.residue T U=559) (center : IsLocalRing.residue T V=2)
    (ng : IsLocalRing.residue T G≠0) (clean : U^2=1+2*U)
    (root : centerTwoCubic (559:IsLocalRing.ResidueField T) (IsLocalRing.residue T G)=0)
    (live : semRead ((residue1031Hom T hp).comp orientedBase) (IsLocalRing.residue T G) actualH2≠0)
    (actual : rawGate G U V=0) (puncture : V-2≠0) :
    ∃ (W : ValuationSubring (AlgebraicClosure K)) (i : T→+*W)
      (j : IsLocalRing.ResidueField T→+*IsLocalRing.ResidueField W) (a w : W),
      W.subtype.comp i=(algebraMap K (AlgebraicClosure K)).comp T.subtype ∧
      (IsLocalRing.residue W).comp i=j.comp (IsLocalRing.residue T) ∧
      centerTwoCubic (i U) a=0 ∧ IsLocalRing.residue W a=IsLocalRing.residue W (i G) ∧
      archiveRawNormalizedR a (i U) (2:W) 0=0 ∧ archiveRawNormalizedR a (i U) (2:W) 1=0 ∧
      i V-2∣i G-a ∧ w*(rawGatePoly (i U) (2:W)).derivative.eval a=1 ∧
      (i V-2)^3∣i G-(rawGateSecondPath (i U) a w).eval (i V-2) := by
  obtain ⟨W,i,j,a,inside,reduce,cubic,same,h0,h1,first⟩:=
    extend_center_two_gate_near T G U V hp orient center ng clean root live actual
  let ρ:=IsLocalRing.residue T
  let σ:=IsLocalRing.residue W
  have read (b : T) : σ (i b)=j (ρ b) := DFunLike.congr_fun reduce b
  have dT : (rawGatePoly (ρ U) (2:IsLocalRing.ResidueField T)).derivative.eval (ρ G)≠0 := by
    change (rawGatePoly (IsLocalRing.residue T U) (2:IsLocalRing.ResidueField T)).derivative.eval
      (ρ G)≠0
    rw [orient]
    exact raw_gate_center_two_simple (residue1031Hom T hp) (ρ G) ng root live
  have dW : (rawGatePoly (σ (i U)) (2:IsLocalRing.ResidueField W)).derivative.eval (σ a)≠0 := by
    have ev : (rawGatePoly (σ (i U)) (2:IsLocalRing.ResidueField W)).derivative.eval (σ a)=
        j ((rawGatePoly (ρ U) (2:IsLocalRing.ResidueField T)).derivative.eval (ρ G)) := by
      have p := raw_gate_poly_map j (ρ U) (2:IsLocalRing.ResidueField T)
      rw [map_ofNat] at p
      change (rawGatePoly (σ (i U)) (2:IsLocalRing.ResidueField W)).derivative.eval
        (IsLocalRing.residue W a)=_
      rw [same,read U,read G,←p,derivative_map,eval_map_apply]
    rw [ev]
    intro bad
    exact dT (j.injective (bad.trans (map_zero j).symm))
  have unit : IsUnit ((rawGatePoly (i U) (2:W)).derivative.eval a) := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    change σ ((rawGatePoly (i U) (2:W)).derivative.eval a)≠0
    rw [←eval_map_apply,←derivative_map,raw_gate_poly_map,map_ofNat]
    exact dW
  obtain ⟨w,iw⟩:=isUnit_iff_exists_inv'.mp unit
  have injective : Function.Injective (W.subtype.comp i) := by
    rw [inside]
    exact (algebraMap K (AlgebraicClosure K)).injective.comp (fun x y h=>Subtype.ext h)
  have ηlive : i V-2≠0 := by
    intro bad
    apply puncture
    apply injective
    change W.subtype (i (V-2))=W.subtype (i 0)
    apply congrArg W.subtype
    simpa only [map_sub,map_ofNat,map_zero] using bad
  have actual' : rawGate (i G) (i U) (i V)=0 := by
    simpa only [raw_gate_map,map_zero] using congrArg i actual
  have z : rawGate a (i U) (2:W)=0 := by simp only [rawGate,gateOf,h0,h1,zero_mul,sub_self]
  exact ⟨W,i,j,a,w,inside,reduce,cubic,same,h0,h1,first,iw,
    raw_gate_second_order_of_first (i G) (i U) (i V) a w ηlive first actual' z iw⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Model
