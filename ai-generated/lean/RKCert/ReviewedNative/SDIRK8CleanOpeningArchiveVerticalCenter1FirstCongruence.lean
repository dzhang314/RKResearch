module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1GateDerivative
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1MomentCofactors

@[expose] public section

/-! First-power diagonal proximity on the actual center-one gate in
the same valued extension as the exact cubic and its side cofactors.
This does not assert any higher jet or actual-minor nonvanishing. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Model
open Polynomial
open VerticalCenter1Sparse (exact_clean_center_one_raw_R01_zero_on_cubic)
open VerticalCenter2Model (rawGate raw_gate_map rawGatePoly raw_gate_poly_eval raw_gate_poly_map
  orientedBase residue1031Hom)
open IntegerPolyRootReplay.QuadraticAffine

theorem raw_gate_near_center_one {R : Type*} [CommRing R] [IsLocalRing R]
    (g u v a : R) (same : IsLocalRing.residue R g=IsLocalRing.residue R a)
    (actual : rawGate g u v=0) (centerRoot : rawGate a u (1:R)=0)
    (simple : (rawGatePoly (IsLocalRing.residue R u) (IsLocalRing.residue R v)).derivative.eval
      (IsLocalRing.residue R a)≠0) : v-1∣g-a := by
  let ρ := IsLocalRing.residue R
  let Q : R[X] := rawGate (C a) (C u) X
  have qEval (y : R) : Q.eval y=rawGate a u y := by
    simpa only [Q,Polynomial.coe_evalRingHom,Polynomial.eval_C,Polynomial.eval_X] using
      raw_gate_map (evalRingHom y) (C a) (C u) (X:R[X])
  obtain ⟨q,diff,_⟩ := RKResearch.Certified.ValuationFiniteJet.divided_difference Q (1:R)
  have jet : (v-1)^1∣(rawGatePoly u v).eval a := by
    rw [pow_one,raw_gate_poly_eval]
    refine ⟨q.eval v,?_⟩
    simpa only [qEval,centerRoot,sub_zero] using diff v
  have deriv : ρ ((rawGatePoly u v).derivative.eval a)≠0 := by
    rw [←eval_map_apply,←derivative_map,raw_gate_poly_map]
    exact simple
  have actual' : (rawGatePoly u v).eval g=0 := by simpa only [raw_gate_poly_eval] using actual
  simpa only [pow_one] using
    RKResearch.Certified.ValuationFiniteJet.implicit_root_close
      (rawGatePoly u v) g a (v-1) 1 same deriv actual' jet

theorem extend_center_one_gate_near {K : Type*} [Field K] [CharZero K]
    (T : ValuationSubring K) (G U V : T) (hp : (1031:IsLocalRing.ResidueField T)=0)
    (orient : IsLocalRing.residue T U=559) (center : IsLocalRing.residue T V=1)
    (ng : IsLocalRing.residue T G≠0) (clean : U^2=1+2*U)
    (root : centerOneCubic (559:IsLocalRing.ResidueField T) (IsLocalRing.residue T G)=0)
    (live : semRead ((residue1031Hom T hp).comp orientedBase) (IsLocalRing.residue T G) actualH1≠0)
    (actual : rawGate G U V=0) :
    ∃ (W : ValuationSubring (AlgebraicClosure K)) (i : T→+*W)
      (j : IsLocalRing.ResidueField T→+*IsLocalRing.ResidueField W) (a : W),
      W.subtype.comp i=(algebraMap K (AlgebraicClosure K)).comp T.subtype ∧
      (IsLocalRing.residue W).comp i=j.comp (IsLocalRing.residue T) ∧
      centerOneCubic (i U) a=0 ∧ IsLocalRing.residue W a=IsLocalRing.residue W (i G) ∧
      IsUnit ((rawGatePoly (i U) (1:W)).derivative.eval a) ∧
      archiveRawNormalizedR a (i U) (1:W) 0=0 ∧ archiveRawNormalizedR a (i U) (1:W) 1=0 ∧
      i V-1∣i G-a := by
  let ρ := IsLocalRing.residue T
  obtain ⟨W,i,j,a,inside,reduce,cubic,same⟩ :=
    extend_with_center_one_cubic T G U hp orient root
  let σ := IsLocalRing.residue W
  have read (b : T) : σ (i b)=j (ρ b) := DFunLike.congr_fun reduce b
  have dt : (rawGatePoly (ρ U) (1:IsLocalRing.ResidueField T)).derivative.eval (ρ G)≠0 := by
    change (rawGatePoly (IsLocalRing.residue T U) (1:IsLocalRing.ResidueField T)).derivative.eval
      (IsLocalRing.residue T G)≠0
    rw [orient]
    exact raw_gate_center_one_simple (residue1031Hom T hp) (ρ G) ng root live
  have dw : (rawGatePoly (σ (i U)) (1:IsLocalRing.ResidueField W)).derivative.eval (σ a)≠0 := by
    have map := raw_gate_poly_map j (ρ U) (1:IsLocalRing.ResidueField T)
    rw [map_one] at map
    rw [same,read U,read G,←map,derivative_map,eval_map_apply]
    intro dead
    exact dt (j.injective (dead.trans (map_zero j).symm))
  have wv : σ (i V)=1 := by
    rw [read V,center,map_one]
  have dwActual : (rawGatePoly (σ (i U)) (σ (i V))).derivative.eval (σ a)≠0 := by
    rw [wv]
    exact dw
  have du : IsUnit ((rawGatePoly (i U) (1:W)).derivative.eval a) := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    change σ ((rawGatePoly (i U) (1:W)).derivative.eval a)≠0
    rw [←eval_map_apply,←derivative_map,raw_gate_poly_map,map_one]
    exact dw
  have e : rawGate (i G) (i U) (i V)=0 := by
    simpa only [raw_gate_map,map_zero] using congrArg i actual
  have cu : (i U)^2=1+2*i U := by
    simpa only [map_pow,map_add,map_one,map_mul,map_ofNat] using congrArg i clean
  have z : rawGate a (i U) (1:W)=0 := by
    rw [raw_gate_center_one_clean_factor a (i U) cu,cubic,zero_mul,mul_zero]
  obtain ⟨h0,h1⟩ := exact_clean_center_one_raw_R01_zero_on_cubic a (i U) cu cubic
  exact ⟨W,i,j,a,inside,reduce,cubic,same,du,h0,h1,
    raw_gate_near_center_one (i G) (i U) (i V) a same.symm e z dwActual⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Model
