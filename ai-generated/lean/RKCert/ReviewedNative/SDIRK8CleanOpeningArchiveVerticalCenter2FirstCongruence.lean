module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2CubicLift
public import RKCert.ReviewedNative.ValuationFiniteImplicitJet

@[expose] public section

/-! The raw gate has a simple root in the oriented center-two residue
when the actual complement is live. A separate result pays first-
power proximity to a supplied exact cubic lift, but no higher jet. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Model
open Polynomial NormalizedTable
open IntegerPolyRootReplay.QuadraticAffine

noncomputable def rawGatePoly {R : Type*} [CommRing R] (u v : R) : R[X] :=
  rawGate X (C u) (C v)

theorem raw_gate_poly_eval {R : Type*} [CommRing R] (u v x : R) :
    (rawGatePoly u v).eval x=rawGate x u v := by
  simpa only [rawGatePoly,Polynomial.coe_evalRingHom,Polynomial.eval_X,Polynomial.eval_C]
    using raw_gate_map (Polynomial.evalRingHom x) (X:R[X]) (C u) (C v)

theorem raw_gate_poly_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R→+*S) (u v : R) :
    (rawGatePoly u v).map f=rawGatePoly (f u) (f v) := by
  simpa only [rawGatePoly,Polynomial.coe_mapRingHom,Polynomial.map_X,Polynomial.map_C]
    using raw_gate_map (Polynomial.mapRingHom f) (X:R[X]) (C u) (C v)

private theorem map_ZP_read {R S : Type*} [CommRing R] [CommRing S] (f : R→+*S)
    (p : IntegerPolyRootReplay.ZP) (x : R) :
    f (IntegerPolyRootReplay.eval p x)=IntegerPolyRootReplay.eval p (f x) := by
  induction p with
  | nil=>simp [IntegerPolyRootReplay.eval]
  | cons a b ih=>simp only [IntegerPolyRootReplay.eval,map_intCast,map_add,map_mul,ih]

private theorem map_quadratic_read {R S : Type*} [CommRing R] [CommRing S]
    (f : R→+*S) (g : Base→+*R) (x : R) (p : QL) :
    f (semRead g x p)=semRead (f.comp g) (f x) p := by
  simp only [semRead,map_add,map_mul,map_ZP_read,RingHom.comp_apply]

theorem raw_gate_center_two_simple {R : Type*} [Field R] (f : PointField→+*R) (x : R)
    (ng : x≠0) (root : centerTwoCubic (559:R) x=0)
    (live : semRead (f.comp orientedBase) x actualH2≠0) :
    (rawGatePoly (559:R) (2:R)).derivative.eval x≠0 := by
  let e : Base→+*R := f.comp orientedBase
  let c : R→+*R[X] := C
  let H : R[X] := semRead (c.comp e) X actualH2
  have fact : rawGatePoly (559:R) (2:R)=C (821:R)*X^6*(centerTwoPoly (559:R)*H) := by
    simpa only [rawGatePoly,center_two_poly_literal,map_ofNat,H,c,e,RingHom.comp_assoc] using
      raw_gate_center_two_factor (c.comp f) (X:R[X])
  have evalHom : (evalRingHom x).comp (c.comp e)=e := by
    apply RingHom.ext
    intro t
    exact Polynomial.eval_C
  have hr : H.eval x=semRead e x actualH2 := by
    have read := map_quadratic_read (evalRingHom x) (c.comp e) (X:R[X]) actualH2
    simpa only [Polynomial.coe_evalRingHom,Polynomial.eval_X,evalHom,H] using read
  have scale : IsUnit (821:PointField) := isUnit_iff_exists_inv.mpr ⟨54,by decide⟩
  have unit : (821:R)≠0 := by simpa only [map_ofNat] using (scale.map f).ne_zero
  have hH : H.eval x≠0 := by
    rw [hr]
    exact live
  rw [fact,derivative_mul,derivative_mul (f:=centerTwoPoly (559:R)) (g:=H)]
  simp only [Polynomial.eval_add,Polynomial.eval_mul,center_two_poly_eval,root,zero_mul,
    mul_zero,zero_add,add_zero,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]
  exact mul_ne_zero (mul_ne_zero unit (pow_ne_zero 6 ng))
    (mul_ne_zero (center_two_cubic_simple f x root) hH)

/-- This congruence uses the exact root of the original raw gate at the
actual V and an exact center-two root at literal V=2. Residue equality
alone is not a principal-power congruence. -/
theorem raw_gate_near_center_two {R : Type*} [CommRing R] [IsLocalRing R]
    (g u v a : R) (same : IsLocalRing.residue R g=IsLocalRing.residue R a)
    (actual : rawGate g u v=0) (centerRoot : rawGate a u (2:R)=0)
    (simple : (rawGatePoly (IsLocalRing.residue R u) (IsLocalRing.residue R v)).derivative.eval
      (IsLocalRing.residue R a)≠0) : v-2∣g-a := by
  let ρ := IsLocalRing.residue R
  let Q : R[X] := rawGate (C a) (C u) X
  have qEval (w : R) : Q.eval w=rawGate a u w := by
    simpa only [Q,Polynomial.coe_evalRingHom,Polynomial.eval_C,Polynomial.eval_X] using
      raw_gate_map (evalRingHom w) (C a) (C u) (X:R[X])
  obtain ⟨q,diff,_⟩ := RKResearch.Certified.ValuationFiniteJet.divided_difference Q (2:R)
  have jet : (v-2)^1∣(rawGatePoly u v).eval a := by
    rw [pow_one,raw_gate_poly_eval]
    refine ⟨q.eval v,?_⟩
    simpa only [qEval,centerRoot,sub_zero] using diff v
  have deriv : ρ ((rawGatePoly u v).derivative.eval a)≠0 := by
    rw [←eval_map_apply,←derivative_map,raw_gate_poly_map]
    exact simple
  have actual' : (rawGatePoly u v).eval g=0 := by simpa only [raw_gate_poly_eval] using actual
  simpa only [pow_one] using
    RKResearch.Certified.ValuationFiniteJet.implicit_root_close (rawGatePoly u v) g a (v-2) 1
      same deriv actual' jet

/-- Transport the paid physical residue reads through one common
overfield and obtain the first principal-power congruence there.
The equations in the conclusion concern the embedded actual U,V,G,
not new opening or diagonal variables. -/
theorem extend_center_two_gate_near {K : Type*} [Field K] [CharZero K]
    (T : ValuationSubring K) (G U V : T) (hp : (1031:IsLocalRing.ResidueField T)=0)
    (orient : IsLocalRing.residue T U=559) (center : IsLocalRing.residue T V=2)
    (ng : IsLocalRing.residue T G≠0) (clean : U^2=1+2*U)
    (root : centerTwoCubic (559:IsLocalRing.ResidueField T) (IsLocalRing.residue T G)=0)
    (live : semRead ((residue1031Hom T hp).comp orientedBase) (IsLocalRing.residue T G) actualH2≠0)
    (actual : rawGate G U V=0) :
    ∃ (W : ValuationSubring (AlgebraicClosure K)) (i : T→+*W)
      (j : IsLocalRing.ResidueField T→+*IsLocalRing.ResidueField W) (a : W),
      W.subtype.comp i=(algebraMap K (AlgebraicClosure K)).comp T.subtype ∧
      (IsLocalRing.residue W).comp i=j.comp (IsLocalRing.residue T) ∧
      centerTwoCubic (i U) a=0 ∧ IsLocalRing.residue W a=IsLocalRing.residue W (i G) ∧
      archiveRawNormalizedR a (i U) (2:W) 0=0 ∧ archiveRawNormalizedR a (i U) (2:W) 1=0 ∧
      i V-2∣i G-a := by
  let ρ := IsLocalRing.residue T
  obtain ⟨W,i,j,a,inside,reduce,cubic,same,h0,h1⟩ :=
    extend_with_center_two_cubic T G U hp orient root clean
  have read (b : T) : IsLocalRing.residue W (i b)=j (ρ b) := DFunLike.congr_fun reduce b
  have dt : (rawGatePoly (ρ U) (ρ V)).derivative.eval (ρ G)≠0 := by
    change (rawGatePoly (IsLocalRing.residue T U) (IsLocalRing.residue T V)).derivative.eval
      (IsLocalRing.residue T G)≠0
    rw [orient,center]
    exact raw_gate_center_two_simple (residue1031Hom T hp) (ρ G) ng root live
  have dw : (rawGatePoly (IsLocalRing.residue W (i U)) (IsLocalRing.residue W (i V))).derivative.eval
      (IsLocalRing.residue W a)≠0 := by
    rw [same,read,read,read,←raw_gate_poly_map j (ρ U) (ρ V),derivative_map,eval_map_apply]
    intro dead
    exact dt (j.injective (dead.trans (map_zero j).symm))
  have e : rawGate (i G) (i U) (i V)=0 := by
    simpa only [raw_gate_map,map_zero] using congrArg i actual
  have z : rawGate a (i U) (2:W)=0 := by simp only [rawGate,gateOf,h0,h1,zero_mul,sub_self]
  exact ⟨W,i,j,a,inside,reduce,cubic,same,h0,h1,
    raw_gate_near_center_two (i G) (i U) (i V) a same.symm e z dw⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Model
