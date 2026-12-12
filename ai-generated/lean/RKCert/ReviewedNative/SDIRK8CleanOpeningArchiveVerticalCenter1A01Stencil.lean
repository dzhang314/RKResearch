module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1A01StencilRear
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1A01ProductRule
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveConstantColumns
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! A signed independent short A01 calculation at an exact center-one
cubic root. The proportional rear term is killed by the centered
wedge. No collinearity pivot, determinant tape, or residue is used. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open Polynomial SmallProjectiveCubicCut
open ArchiveQ0.ExteriorPencil ArchiveQ0.ExteriorPencil.NormalizedColumns
open ArchiveQ0.ExteriorPencil.ConstantColumns
open VerticalCenter1Model (centerOneCubic)
open VerticalCenter1Sparse (e12 oneE02 center_one_fixed_front_W_v_coeff
  center_one_normalized_wedge_scale center_one_side_cross_zero
  normalized_two_one_scale normalized_three_one_scale)
open VerticalCenter2Cross (cross det_as_cross contractCross)
open VerticalCenter2Pivot (segreCoeff segre_det_coeff_one)
open _root_.RKResearch.Certified.PolynomialRankOneConstantColumns (add scale)

variable {R : Type*} [CommRing R]

private theorem cofactor_tangent_coeff (a u : R) (i : Fin 4) :
    (centerOneCofactorRearPoly a u i).derivative.eval 1=
      (archiveRawNormalizedR (C a) (C u) (X+C (1:R)) i).coeff 1 := by
  rw [←taylor_coeff_one,Polynomial.taylor_apply]
  change ((eval₂RingHom (C : R →+* R[X]) (X+C (1:R)))
    (archiveRawNormalizedR (C a) (C u) (X:R[X]) i)).coeff 1=_
  have h := archive_raw_normalized_R_map
    (eval₂RingHom (C : R →+* R[X]) (X+C (1:R))) (C a) (C u) (X:R[X]) i
  simpa only [Polynomial.coe_eval₂RingHom,eval₂_C,eval₂_X] using
    congrArg (fun p : R[X]=>p.coeff 1) h

private theorem col_const (a u : R) (i : Fin 4) :
    segreCoeff (normalized (C a) (C u) (X+C (1:R)) i) 0=normalized a u (1:R) i := by
  let f : R[X]→+*R := evalRingHom 0
  have fa : f (C a)=a := eval_C
  have fu : f (C u)=u := eval_C
  have fv : f (X+C (1:R))=1 := by
    simp only [f,coe_evalRingHom,eval_add,eval_X,eval_C,zero_add]
  have h:=normalized_map f (C a) (C u) (X+C (1:R)) i
  rw [fa,fu,fv] at h
  simpa only [mapColumn,segreCoeff,coeff_zero_eq_eval_zero,f,coe_evalRingHom] using h

private theorem neg_one_col_first (q : Segre.Col R[X]) :
    segreCoeff (scale (-1:R[X]) q) 1=scale (-1:R) (segreCoeff q 1) := by
  simp only [segreCoeff,scale,neg_one_mul,coeff_neg]

private theorem col_two_first (a u : R) :
    segreCoeff (normalized (C a) (C u) (X+C (1:R)) 2) 1=
      add (scale (4:R) (normalized a u (1:R) 2)) (scale (4*a^3) (Y a (J a u) oneE02)) := by
  change segreCoeff (scale (-1) (Y (C a) (J (C a) (C u)) (W (C a) (X+C (1:R))))) 1=_
  have m : mapKernel C (J a u)=J (C a) (C u) := J_map C a u
  rw [neg_one_col_first,←m,center_one_fixed_front_W_v_coeff]
  change scale (-1:R) (subColumn (scale (4:R) (Y a (J a u) (W a (1:R))))
    (scale (4*a^3) (Y a (J a u) oneE02)))=
      add (scale (4:R) (scale (-1:R) (Y a (J a u) (W a (1:R))))) (scale (4*a^3) (Y a (J a u) oneE02))
  simp only [scale,add,subColumn]
  congr 1 <;> ring

private theorem col_three_first (a u : R) :
    segreCoeff (normalized (C a) (C u) (X+C (1:R)) 3) 1=
      subColumn (scale (4:R) (normalized a u (1:R) 3)) (scale (4*a^3) (Y a (W a u) oneE02)) := by
  change segreCoeff (Y (C a) (W (C a) (C u)) (W (C a) (X+C (1:R)))) 1=_
  have m : mapKernel C (W a u)=W (C a) (C u) := W_map C a u
  rw [←m,center_one_fixed_front_W_v_coeff]
  rfl

private theorem det_without_proportional (p a b l m : Segre.Col R) (s : R)
    (zero : Segre.det p a b=0) :
    Segre.det p (add (scale (4:R) a) (scale s l)) b+
      Segre.det p a (subColumn (scale (4:R) b) (scale s m))=
        s*(Segre.det p l b-Segre.det p a m) := by
  simp only [Segre.det,add,scale,subColumn] at zero ⊢
  linear_combination (8:R)*zero

/-- The two new reads here are only the e02 column with each front kernel. -/
def centerOneA01Polar (a u : R) (p : Segre.Col R) : R :=
  Segre.det p (Y a (J a u) oneE02) (Y a (W a u) e12)+
    Segre.det p (Y a (J a u) e12) (Y a (W a u) oneE02)

theorem center_one_cofactor_side_derivatives [IsDomain R] [CharZero R] (a u : R)
    (clean : u^2=1+2*u) (cubic : centerOneCubic u a=0) :
    (centerOneCofactorRearPoly a u 0).derivative.eval 1=
      (-(16:R)*a^5)*centerOneA01Polar a u (normalized a u (1:R) 1) ∧
    (centerOneCofactorRearPoly a u 1).derivative.eval 1=
      ((16:R)*a^5)*centerOneA01Polar a u (normalized a u (1:R) 0) := by
  let z:=normalized a u (1:R)
  let t:=normalized (C a) (C u) (X+C (1:R))
  let d (i : Fin 4):=segreCoeff (t i) 1
  have w (i : Fin 3) : cross (z 2) (z 3) i=0 := by
    change cross (normalized a u (1:R) 2) (normalized a u (1:R) 3) i=0
    rw [center_one_normalized_wedge_scale,center_one_side_cross_zero a u clean cubic i,mul_zero]
  have zero (p : Segre.Col R) : Segre.det p (z 2) (z 3)=0 := by
    rw [det_as_cross]
    simp only [contractCross,w,mul_zero,sub_zero,add_zero]
  have base (i : Fin 4) : segreCoeff (t i) 0=z i := col_const a u i
  have shorten (p : Segre.Col R) :
      Segre.det p (d 2) (z 3)+Segre.det p (z 2) (d 3)=
        (-(16:R)*a^5)*centerOneA01Polar a u p := by
    change Segre.det p (segreCoeff (t 2) 1) (z 3)+
      Segre.det p (z 2) (segreCoeff (t 3) 1)=_
    have d₂ : segreCoeff (t 2) 1=add (scale (4:R) (z 2))
        (scale (4*a^3) (Y a (J a u) oneE02)) := col_two_first a u
    have d₃ : segreCoeff (t 3) 1=subColumn (scale (4:R) (z 3))
        (scale (4*a^3) (Y a (W a u) oneE02)) := col_three_first a u
    rw [d₂,d₃,det_without_proportional _ _ _ _ _ _ (zero p)]
    change (4*a^3)*(Segre.det p (Y a (J a u) oneE02) (normalized a u (1:R) 3)-
      Segre.det p (normalized a u (1:R) 2) (Y a (W a u) oneE02))=_
    rw [normalized_two_one_scale,normalized_three_one_scale]
    simp only [centerOneA01Polar,Segre.det,scale]
    ring
  constructor
  · rw [cofactor_tangent_coeff]
    change (Segre.det (t 1) (t 2) (t 3)).coeff 1=_
    rw [segre_det_coeff_one,base 1,base 2,base 3]
    change Segre.det (d 1) (z 2) (z 3)+_+_=_
    rw [zero,zero_add]
    exact shorten (z 1)
  · rw [cofactor_tangent_coeff]
    change (-Segre.det (t 0) (t 2) (t 3)).coeff 1=_
    rw [coeff_neg,segre_det_coeff_one,base 0,base 2,base 3]
    change -(Segre.det (d 0) (z 2) (z 3)+_+_)=_
    rw [zero,zero_add]
    have hs:=congrArg Neg.neg (shorten (z 0))
    convert hs using 1 <;> ring

def centerOneA01Stencil (a u : R) : R :=
  let p:=normalized a u (1:R)
  Segre.det (p 0) (p 1) (Y a (J a u) e12)*centerOneA01Polar a u (p 1)+
    Segre.det (p 0) (p 1) (Y a (W a u) e12)*centerOneA01Polar a u (p 0)

/-- The raw numerator retains the full diagonal factor a^6; this
statement does not divide by a or either centered cofactor. -/
theorem center_one_A01_e02_cleared [IsDomain R] [CharZero R] (a u : R)
    (clean : u^2=1+2*u) (cubic : centerOneCubic u a=0) :
    a^6*centerOneA01 a u=(64:R)*a^7*centerOneA01Stencil a u := by
  let p:=normalized a u (1:R)
  have r₂ : archiveRawNormalizedR a u (1:R) 2=
      (-(4:R)*a^2)*Segre.det (p 0) (p 1) (Y a (W a u) e12) := by
    change Segre.det (p 0) (p 1) (normalized a u (1:R) 3)=_
    rw [normalized_three_one_scale]
    simp only [Segre.det,scale]
    ring
  have r₃ : archiveRawNormalizedR a u (1:R) 3=
      (-(4:R)*a^2)*Segre.det (p 0) (p 1) (Y a (J a u) e12) := by
    change -Segre.det (p 0) (p 1) (normalized a u (1:R) 2)=_
    rw [normalized_two_one_scale]
    simp only [Segre.det,scale]
    ring
  obtain ⟨s₀,s₁⟩:=center_one_cofactor_side_derivatives a u clean cubic
  rw [center_one_A01_product_rule_on_cubic a u clean cubic,r₂,r₃,s₀,s₁]
  unfold centerOneA01Stencil
  ring

theorem center_one_A01_eq_e02 [IsDomain R] [CharZero R] (a u : R)
    (clean : u^2=1+2*u) (cubic : centerOneCubic u a=0) (live : a≠0) :
    centerOneA01 a u=(64:R)*a*centerOneA01Stencil a u := by
  apply mul_left_cancel₀ (pow_ne_zero 6 live)
  rw [center_one_A01_e02_cleared a u clean cubic]
  ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
