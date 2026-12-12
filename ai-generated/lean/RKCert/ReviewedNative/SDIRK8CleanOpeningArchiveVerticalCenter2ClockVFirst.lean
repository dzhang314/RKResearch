module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2ClockColumnFirst
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2ClockWedgeFirst
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2ProjectedWScalar
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2ProjectedWScalar
import Mathlib.Tactic.Ring

@[expose] public section

/-! Literal V partials at the clock cubic. The terms differentiating
the two J-rear columns drop out. Only one fixed projected W
variation remains, and no cofactor is divided. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Pivot
open Polynomial SmallProjectiveCubicCut ArchiveQ0
open ArchiveQ0.ExteriorPencil ArchiveQ0.ExteriorPencil.NormalizedColumns
open ArchiveQ0.ExteriorPencil.ConstantColumns ArchiveQ0.ExteriorPencil.ReducedDeck
open VerticalCenter2Model VerticalCenter2Cross
open IntegerPolyRootReplay.QuadraticAffine
open _root_.RKResearch.Certified.PolynomialRankOneConstantColumns (add scale)
open _root_.RKResearch.Certified.PolynomialFourColumnGuard

variable {R : Type*} [CommRing R]

noncomputable def literalRawV (u a : R) (i : Fin 4) : R :=
  (archiveRawNormalizedR (C a) (C u) (rearVPoly R) i).coeff 1

/-- Fixed projected front, with the W'_V term supported at 02,03,12. -/
def compactProjectedWA (u a : R) : Segre.Col R :=
  let r:=archiveRawNormalizedR a u (2:R)
  Y a (projectedWKernel a u (r 2) (r 3)) (rearWCore a)

private def zeroCol : Segre.Col R := ⟨0,0,0⟩

private theorem last_columns_relation (z : Fin 4→Segre.Col R)
    (e₀ : cofactors z 0=0) (e₁ : cofactors z 1=0) :
    add (scale (cofactors z 2) (z 2)) (scale (cofactors z 3) (z 3))=zeroCol := by
  have a :
      add (add (scale (cofactors z 0) (z 0)) (scale (cofactors z 1) (z 1)))
        (add (scale (cofactors z 2) (z 2)) (scale (cofactors z 3) (z 3)))=zeroCol := by
    simp only [add,scale,zeroCol]
    congr 1 <;> simp [cofactors,Segre.det] <;> ring
  simpa only [e₀,e₁,scale,add,zero_mul,add_zero,zero_add] using a

private theorem rear_combination (g u v x y : R) :
    Y g (projectedWKernel g u x y) (W g v)=
      subColumn (scale (-x) (normalized g u v 2)) (scale y (normalized g u v 3)) := by
  change Y g (subKernel (scaleKernel x (J g u)) (scaleKernel y (W g u))) (W g v)=
    subColumn (scale (-x) (scale (-1) (Y g (J g u) (W g v)))) (scale y (Y g (W g u) (W g v)))
  rw [Y_sub_left,Y_scale_left,Y_scale_left]
  simp only [subColumn,scale]
  congr 1 <;> ring

private theorem complement_zero (x y : R) (p q : Segre.Col R)
    (h : add (scale x p) (scale y q)=zeroCol) :
    subColumn (scale (-x) p) (scale y q)=zeroCol := by
  have e : subColumn (scale (-x) p) (scale y q)=scale (-1) (add (scale x p) (scale y q)) := by
    simp only [subColumn,scale,add]
    congr 1 <;> ring
  rw [e,h]
  simp [scale,zeroCol]

private theorem first_scaled_sub (x y : R) (p q : Segre.Col R[X]) :
    segreCoeff (subColumn (scale (C x) p) (scale (C y) q)) 1=
      subColumn (scale x (segreCoeff p 1)) (scale y (segreCoeff q 1)) := by
  simp only [segreCoeff,subColumn,scale,coeff_sub,coeff_C_mul]

private theorem center_v_col_const (u a : R) (i : Fin 4) :
    segreCoeff (normalized (C a) (C u) (rearVPoly R) i) 0=normalized a u (2:R) i := by
  let e : R[X]→+*R := evalRingHom 0
  have ea : e (C a)=a := eval_C
  have eu : e (C u)=u := eval_C
  have ev : e (rearVPoly R)=2 := by
    change (rearVPoly R).eval 0=2
    simp [rearVPoly]
  have h := normalized_map e (C a) (C u) (rearVPoly R) i
  rw [ea,eu,ev] at h
  simpa only [mapColumn,segreCoeff,coeff_zero_eq_eval_zero,e,coe_evalRingHom] using h

private theorem delta_det_generic (r₂ r₃ g₀ g₁ : R)
    (z₀ z₁ z₂ z₃ d₂ d₃ : Segre.Col R)
    (h : add (scale r₂ z₂) (scale r₃ z₃)=zeroCol) :
    r₂*(g₀*(-Segre.det z₀ d₂ z₃-Segre.det z₀ z₂ d₃)-
      g₁*(Segre.det z₁ d₂ z₃+Segre.det z₁ z₂ d₃))=
      Segre.det (add (scale g₀ z₀) (scale g₁ z₁))
        (subColumn (scale (-r₂) d₂) (scale r₃ d₃)) z₃ := by
  let p:=add (scale g₀ z₀) (scale g₁ z₁)
  let a:=subColumn (scale (-r₂) d₂) (scale r₃ d₃)
  have d : r₂*(g₀*(-Segre.det z₀ d₂ z₃-Segre.det z₀ z₂ d₃)-
      g₁*(Segre.det z₁ d₂ z₃+Segre.det z₁ z₂ d₃))=
        Segre.det p a z₃-Segre.det p (add (scale r₂ z₂) (scale r₃ z₃)) d₃ := by
    simp only [p,a,Segre.det,add,scale,subColumn]
    ring
  rw [d,h]
  simp [Segre.det,zeroCol,p,a]

theorem raw_projected_V_delta (f : Base→+*R) (a G₀ G₁ : R)
    (root : centerTwoCubic (f baseOpening) a=0) :
    let u:=f baseOpening
    let r:=archiveRawNormalizedR a u (2:R)
    let z:=normalized a u (2:R)
    let P:=add (scale G₀ (z 0)) (scale G₁ (z 1))
    r 2*(G₀*literalRawV u a 1-G₁*literalRawV u a 0)=
      Segre.det P (compactProjectedWA u a) (z 3) := by
  let u:=f baseOpening
  let r:=archiveRawNormalizedR a u (2:R)
  let z:=normalized a u (2:R)
  let t:=normalized (C a) (C u) (rearVPoly R)
  let d (i : Fin 4):=segreCoeff (t i) 1
  let k:=projectedWKernel a u (r 2) (r 3)
  obtain ⟨r0,r1⟩:=literal_raw_wedge_factor f a
  have e0 : cofactors z 0=0 := by simpa only [root,zero_mul,archiveRawNormalizedR,z,u] using r0
  have e1 : cofactors z 1=0 := by simpa only [root,zero_mul,neg_zero,archiveRawNormalizedR,z,u] using r1
  have rel : add (scale (r 2) (z 2)) (scale (r 3) (z 3))=zeroCol :=
    last_columns_relation z e0 e1
  have vanish (w : Segre.Col R) : Segre.det w (z 2) (z 3)=0 := by
    have zQ (i : Fin 3) : cross (z 2) (z 3) i=0 := by
      have e := literal_normalized_wedge_factor f a i
      simpa only [root,zero_mul] using e
    rw [det_as_cross]
    simp only [contractCross,zQ,mul_zero,sub_zero,add_zero]
  have zC (i : Fin 4) : segreCoeff (t i) 0=z i := center_v_col_const u a i
  have v0 : literalRawV u a 0=Segre.det (z 1) (d 2) (z 3)+Segre.det (z 1) (z 2) (d 3) := by
    change (Segre.det (t 1) (t 2) (t 3)).coeff 1=_
    rw [segre_det_coeff_one,zC 1,zC 2,zC 3]
    change Segre.det (d 1) (z 2) (z 3)+_+_=_
    rw [vanish,zero_add]
  have v1 : literalRawV u a 1= -Segre.det (z 0) (d 2) (z 3)-Segre.det (z 0) (z 2) (d 3) := by
    change (-Segre.det (t 0) (t 2) (t 3)).coeff 1=_
    rw [coeff_neg,segre_det_coeff_one,zC 0,zC 2,zC 3]
    change -(Segre.det (d 0) (z 2) (z 3)+_+_)=_
    rw [vanish,zero_add]
    ring
  have base : Y a k (W a (2:R))=zeroCol := by
    change Y a (projectedWKernel a u (r 2) (r 3)) (W a (2:R))=_
    rw [rear_combination]
    exact complement_zero (r 2) (r 3) (z 2) (z 3) rel
  have A : compactProjectedWA u a=subColumn (scale (-(r 2)) (d 2)) (scale (r 3) (d 3)) := by
    have e := congrArg (fun p : Segre.Col R[X]=>segreCoeff p 1)
      (rear_combination (C a) (C u) (rearVPoly R) (C (r 2)) (C (r 3)))
    have kC : projectedWKernel (C a) (C u) (C (r 2)) (C (r 3))=mapKernel C k :=
      (projected_kernel_map C a u (r 2) (r 3)).symm
    have negC : -(C (r 2):R[X])=C (-(r 2)) := (map_neg C (r 2)).symm
    rw [kC,fixed_front_W_coeff_one,base,negC,first_scaled_sub] at e
    simpa only [add,scale,zeroCol,mul_zero,add_zero,compactProjectedWA] using e
  change r 2*(G₀*literalRawV u a 1-G₁*literalRawV u a 0)=
    Segre.det (add (scale G₀ (z 0)) (scale G₁ (z 1))) (compactProjectedWA u a) (z 3)
  rw [v0,v1,A]
  exact delta_det_generic (r 2) (r 3) G₀ G₁ (z 0) (z 1) (z 2) (z 3) (d 2) (d 3) rel

/-- One weighted compact scalar without the literal C' and α units. -/
def clockCompactWeighted (f : Base→+*R) (a : R) : R :=
  let u:=f baseOpening
  archiveRawNormalizedR a u (2:R) 2*
    contractCross (compactProjectedWA u a) (clockWedgeQ f a)

private theorem weighted_det (s : R) (p q a w : Segre.Col R) (l : Fin 3→R) :
    Segre.det (add (scale (s*contractCross q l) p) (scale (-(s*contractCross p l)) q)) a w=
      s*(contractCross q l*Segre.det p a w-contractCross p l*Segre.det q a w) := by
  simp only [Segre.det,contractCross,add,scale]
  ring

/-- The cleared numerator of the first projected raw derivative.
The actual Hasse-path specialization will be kept separate from
this two-partial identity. -/
theorem raw_projected_V_delta_weighted [IsDomain R] (f : Base→+*R) (a : R)
    (h840 : (840:R)≠0) (root : centerTwoCubic (f baseOpening) a=0) :
    let u:=f baseOpening
    archiveRawNormalizedR a u (2:R) 2*
      (literalRawG u a 0*literalRawV u a 1-literalRawG u a 1*literalRawV u a 0)=
      wedgeSlopeScale u a*clockCompactWeighted f a := by
  let u:=f baseOpening
  let r:=archiveRawNormalizedR a u (2:R)
  let z:=normalized a u (2:R)
  let G₀:=literalRawG u a 0
  let G₁:=literalRawG u a 1
  let A:=compactProjectedWA u a
  let q:=clockWedgeQ f a
  let t:=wedgeSlopeScale u a
  have dg := raw_projected_V_delta f a G₀ G₁ root
  have d0 : G₀=t*contractCross (z 1) q := (raw_diagonal_first_wedge f a root).1
  have d1 : G₁= -(t*contractCross (z 0) q) := (raw_diagonal_first_wedge f a root).2
  have hor : contractCross (z 3) q=0 := clock_wedge_orthogonal f a h840
  have mr : Segre.det (z 0) (z 1) (z 3)=r 2 := rfl
  change r 2*(G₀*literalRawV u a 1-G₁*literalRawV u a 0)=t*(r 2*contractCross A q)
  rw [dg,d0,d1,weighted_det,contract_cross_det_difference,hor,mul_zero,sub_zero,mr]

private theorem compact_projected_W_map {S : Type*} [CommRing S]
    (h : R→+*S) (u a : R) :
    mapColumn h (compactProjectedWA u a)=compactProjectedWA (h u) (h a) := by
  simp only [compactProjectedWA,Y_map,projected_kernel_map,rear_core_map,
    archive_raw_normalized_R_map,map_ofNat]

theorem clock_compact_weighted_map {S : Type*} [CommRing S]
    (h : R→+*S) (f : Base→+*R) (a : R) :
    h (clockCompactWeighted f a)=clockCompactWeighted (h.comp f) (h a) := by
  simp only [clockCompactWeighted,map_mul,archive_raw_normalized_R_map,map_ofNat,
    contract_cross_map,compact_projected_W_map,clock_wedge_q_map,RingHom.comp_apply]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Pivot
