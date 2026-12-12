module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0PathTangent
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0MomentCofactors
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0RearWFirst
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2ClockVFirst
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2ClockVFirst
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveConstantColumns
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! Signed reduction of the cleared center-zero first head to
one projected exterior column and one small determinant. The
proportional -5W part cancels by the exact last-column Laplace
relation. No residue values or unit are established. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Head
open Polynomial SmallProjectiveCubicCut ArchiveQ0
open ArchiveQ0.ExteriorPencil ArchiveQ0.ExteriorPencil.NormalizedColumns
open ArchiveQ0.ExteriorPencil.ConstantColumns ArchiveQ0.ExteriorPencil.ReducedDeck
open VerticalCenter0Model
open VerticalCenter0Sparse
open VerticalCenter2Model (rawGatePoly)
open VerticalCenter2Cross (cross cross_scale det_as_cross contractCross)
open VerticalCenter2Pivot (segreCoeff segre_det_coeff_one zeroCol last_columns_relation delta_det_generic)
open _root_.RKResearch.Certified.PolynomialRankOneConstantColumns (add scale)

variable {R : Type*} [CommRing R]

private theorem zero_col_const (u a : R) (i : Fin 4) :
    segreCoeff (normalized (C a) (C u) (X:R[X]) i) 0=normalized a u (0:R) i := by
  let f : R[X]→+*R:=evalRingHom 0
  have fa : f (C a)=a := eval_C
  have fu : f (C u)=u := eval_C
  have fx : f (X:R[X])=0 := eval_X
  have e:=normalized_map f (C a) (C u) (X:R[X]) i
  rw [fa,fu,fx] at e
  simpa only [mapColumn,segreCoeff,coeff_zero_eq_eval_zero,f,coe_evalRingHom] using e

private theorem neg_one_col_first (q : Segre.Col R[X]) :
    segreCoeff (scale (-1:R[X]) q) 1=scale (-1:R) (segreCoeff q 1) := by
  simp only [segreCoeff,scale,neg_one_mul,coeff_neg]

private theorem zero_col_two_first (u a : R) :
    segreCoeff (normalized (C a) (C u) (X:R[X]) 2) 1=
      add (scale (-5:R) (normalized a u (0:R) 2)) (scale (16*a) (Y a (J a u) zeroE13)) := by
  change segreCoeff (scale (-1) (Y (C a) (J (C a) (C u)) (W (C a) (X:R[X])))) 1=_
  have m : mapKernel C (J a u)=J (C a) (C u) := J_map C a u
  rw [neg_one_col_first,←m,center_zero_fixed_front_W_v_coeff]
  change scale (-1:R) (subColumn (scale (-5:R) (Y a (J a u) (W a (0:R))))
    (scale (16*a) (Y a (J a u) zeroE13)))=
      add (scale (-5:R) (scale (-1:R) (Y a (J a u) (W a (0:R))))) (scale (16*a) (Y a (J a u) zeroE13))
  simp only [scale,add,subColumn]
  congr 1 <;> ring

private theorem zero_col_three_first (u a : R) :
    segreCoeff (normalized (C a) (C u) (X:R[X]) 3) 1=
      subColumn (scale (-5:R) (normalized a u (0:R) 3)) (scale (16*a) (Y a (W a u) zeroE13)) := by
  change segreCoeff (Y (C a) (W (C a) (C u)) (W (C a) (X:R[X]))) 1=_
  have m : mapKernel C (W a u)=W (C a) (C u) := W_map C a u
  rw [←m,center_zero_fixed_front_W_v_coeff]
  rfl

def centerZeroProjectedW (g u : R) : Segre.Col R :=
  let r:=archiveRawNormalizedR g u (0:R)
  Y g (subKernel (scaleKernel (r 2) (J g u)) (scaleKernel (r 3) (W g u))) zeroE13

def centerZeroHeadWeighted (g u A₀ A₁ : R) : R :=
  let p:=normalized g u (0:R)
  Segre.det (add (scale A₀ (p 0)) (scale A₁ (p 1)))
    (scale (-(16*g)) (centerZeroProjectedW g u)) (p 3)

omit [CommRing R] in
private theorem head_col_eq (p q : Segre.Col R) (ha : p.a=q.a) (hb : p.b=q.b) (hc : p.c=q.c) :
    p=q := by
  cases p
  cases q
  simp_all

/-- The derivative term proportional to W drops out only after
applying exact signed Laplace at the actual cubic. -/
private theorem projected_first_of_laplace (u a r₂ r₃ : R)
    (rel : add (scale r₂ (normalized a u (0:R) 2))
      (scale r₃ (normalized a u (0:R) 3))=zeroCol) :
    let t:=normalized (C a) (C u) (X:R[X])
    subColumn (scale (-r₂) (segreCoeff (t 2) 1)) (scale r₃ (segreCoeff (t 3) 1))=
      scale (-(16*a)) (Y a (subKernel (scaleKernel r₂ (J a u)) (scaleKernel r₃ (W a u))) zeroE13) := by
  dsimp only
  rw [zero_col_two_first,zero_col_three_first,Y_sub_left,Y_scale_left,Y_scale_left]
  have ha:=congrArg (fun z : Segre.Col R=>z.a) rel
  have hb:=congrArg (fun z : Segre.Col R=>z.b) rel
  have hc:=congrArg (fun z : Segre.Col R=>z.c) rel
  apply head_col_eq
  · simp only [zeroCol,add,scale,subColumn] at ha ⊢
    linear_combination (5:R)*ha
  · simp only [zeroCol,add,scale,subColumn] at hb ⊢
    linear_combination (5:R)*hb
  · simp only [zeroCol,add,scale,subColumn] at hc ⊢
    linear_combination (5:R)*hc

theorem center_zero_projected_V_delta [IsDomain R] [CharZero R] (u a A₀ A₁ : R)
    (clean : u^2=1+2*u) (cubic : centerZeroCubic u a=0) :
    archiveRawNormalizedR a u (0:R) 2*
      (A₀*literalZeroRawV u a 1-A₁*literalZeroRawV u a 0)=centerZeroHeadWeighted a u A₀ A₁ := by
  let r:=archiveRawNormalizedR a u (0:R)
  let z:=normalized a u (0:R)
  let t:=normalized (C a) (C u) (X:R[X])
  let d (i : Fin 4):=segreCoeff (t i) 1
  obtain ⟨e0,e1⟩:=exact_clean_center_zero_raw_R01_zero_on_cubic a u clean cubic
  have rel : add (scale (r 2) (z 2)) (scale (r 3) (z 3))=zeroCol :=
    last_columns_relation z e0 e1
  have q (i : Fin 3) : cross (z 2) (z 3) i=0 := by
    change cross (normalized a u (0:R) 2) (normalized a u (0:R) 3) i=0
    rw [normalized_two_zero_scale,normalized_three_zero_scale,cross_scale,
      center_zero_side_cross_zero a u clean cubic i,mul_zero]
  have vanish (p : Segre.Col R) : Segre.det p (z 2) (z 3)=0 := by
    rw [det_as_cross]
    simp only [contractCross,q,mul_zero,sub_zero,add_zero]
  have base (i : Fin 4) : segreCoeff (t i) 0=z i := zero_col_const u a i
  have b0 : literalZeroRawV u a 0=Segre.det (z 1) (d 2) (z 3)+Segre.det (z 1) (z 2) (d 3) := by
    change (Segre.det (t 1) (t 2) (t 3)).coeff 1=_
    rw [segre_det_coeff_one,base 1,base 2,base 3]
    change Segre.det (d 1) (z 2) (z 3)+_+_=_
    rw [vanish,zero_add]
  have b1 : literalZeroRawV u a 1= -Segre.det (z 0) (d 2) (z 3)-Segre.det (z 0) (z 2) (d 3) := by
    change (-Segre.det (t 0) (t 2) (t 3)).coeff 1=_
    rw [coeff_neg,segre_det_coeff_one,base 0,base 2,base 3]
    change -(Segre.det (d 0) (z 2) (z 3)+_+_)=_
    rw [vanish,zero_add]
    ring
  have signed : subColumn (scale (-(r 2)) (d 2)) (scale (r 3) (d 3))=
      scale (-(16*a)) (centerZeroProjectedW a u) := projected_first_of_laplace u a (r 2) (r 3) rel
  change r 2*(A₀*literalZeroRawV u a 1-A₁*literalZeroRawV u a 0)=
    Segre.det (add (scale A₀ (z 0)) (scale A₁ (z 1)))
      (scale (-(16*a)) (centerZeroProjectedW a u)) (z 3)
  rw [b0,b1,←signed]
  exact delta_det_generic (r 2) (r 3) A₀ A₁ (z 0) (z 1) (z 2) (z 3) (d 2) (d 3) rel

theorem center_zero_path_weighted_det [IsDomain R] [CharZero R] (u a w : R)
    (clean : u^2=1+2*u) (cubic : centerZeroCubic u a=0)
    (inverse : w*(rawGatePoly u (0:R)).derivative.eval a=1) :
    (rawGatePoly u (0:R)).derivative.eval a*
        (rawZeroCofactorPath (rawGateZeroSecondPath u a w) u 0).coeff 1=
      centerZeroHeadWeighted a u (literalZeroRawG u a 0) (literalZeroRawG u a 1) := by
  obtain ⟨e0,e1⟩:=exact_clean_center_zero_raw_R01_zero_on_cubic a u clean cubic
  rw [raw_gate_zero_path_cleared_head u a w inverse e0 e1]
  exact center_zero_projected_V_delta u a _ _ clean cubic

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Head
