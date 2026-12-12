module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1ColumnEuler
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1A01Stencil
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! At the exact centered cubic, both signed cofactors have zero
first derivative in direction (a²,1). The common diagonal
action on the last two columns acts on their zero wedge, not
on any chosen nonzero pivot. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open Polynomial SmallProjectiveCubicCut
open ArchiveQ0.ExteriorPencil ArchiveQ0.ExteriorPencil.NormalizedColumns
open ArchiveQ0.ExteriorPencil.ConstantColumns (mapColumn normalized_map)
open VerticalCenter2Cross (cross det_as_cross contractCross)
open VerticalCenter1Model (centerOneCubic)
open VerticalCenter1Sparse (e12 oneE02 normalized_two_one_scale normalized_three_one_scale
  center_one_normalized_wedge_scale center_one_side_cross_zero literalOneDiagColumn
  center_one_normalized_diagonal_euler oneSideEulerWeight)
open _root_.RKResearch.Certified.PolynomialRankOneConstantColumns (scale)

variable {R : Type*} [CommRing R]

noncomputable def centerOneCofactorDiagPoly (u : R) (i : Fin 4) : R[X] :=
  archiveRawNormalizedR (X:R[X]) (C u) (1:R[X]) i

private noncomputable def colDerivEval (a : R) (p : Segre.Col R[X]) : Segre.Col R :=
  ⟨p.a.derivative.eval a,p.b.derivative.eval a,p.c.derivative.eval a⟩

private theorem det_diff (a : R) (p q r : Segre.Col R[X]) :
    let e:=mapColumn (evalRingHom a)
    (Segre.det p q r).derivative.eval a=
      Segre.det (colDerivEval a p) (e q) (e r)+Segre.det (e p) (colDerivEval a q) (e r)+
        Segre.det (e p) (e q) (colDerivEval a r) := by
  simp only [Segre.det,derivative_add,derivative_sub,derivative_mul,eval_add,eval_sub,
    eval_mul,mapColumn,colDerivEval,coe_evalRingHom]
  ring

private theorem weighted_det_zero (p x y : Segre.Col R) (w : ∀j,cross x y j=0) :
    Segre.det p (oneSideEulerWeight x) y+Segre.det p x (oneSideEulerWeight y)=0 := by
  have w₀ : x.a*y.b-x.b*y.a=0 := w 0
  have w₁ : x.a*y.c-x.c*y.a=0 := w 1
  have w₂ : x.b*y.c-x.c*y.b=0 := w 2
  simp only [Segre.det,oneSideEulerWeight]
  linear_combination (27*p.c)*w₀-(28*p.b)*w₁+(27*p.a)*w₂

private theorem signed_pole_det (a : R) (p d x y xd yd l m : Segre.Col R)
    (w : ∀j,cross x y j=0)
    (hx : scale a xd=subColumn (oneSideEulerWeight x) (scale (4*a^2) l))
    (hy : scale a yd=subColumn (oneSideEulerWeight y) (scale (-(4:R)*a^2) m)) :
    a^2*(Segre.det d x y+Segre.det p xd y+Segre.det p x yd)=
      (-(4:R)*a^3)*(Segre.det p l y-Segre.det p x m) := by
  have z : Segre.det d x y=0 := by
    rw [det_as_cross]
    simp only [contractCross,w,mul_zero,sub_zero,add_zero]
  calc
    _=a*(Segre.det p (scale a xd) y+Segre.det p x (scale a yd)) := by
      rw [z,zero_add]
      simp only [Segre.det,scale]
      ring
    _=_ := by
      rw [hx,hy]
      have e:=weighted_det_zero p x y w
      simp only [Segre.det,subColumn,scale] at e ⊢
      linear_combination a*e

private theorem center_one_diagonal_cofactor_signed [IsDomain R] [CharZero R] (a u : R)
    (clean : u^2=1+2*u) (root : centerOneCubic u a=0) :
    a^2*(centerOneCofactorDiagPoly u 0).derivative.eval a=
      ((16:R)*a^5)*centerOneA01Polar a u (normalized a u (1:R) 1) ∧
    a^2*(centerOneCofactorDiagPoly u 1).derivative.eval a=
      (-(16:R)*a^5)*centerOneA01Polar a u (normalized a u (1:R) 0) := by
  let z:=normalized a u (1:R)
  let P:=normalized (X:R[X]) (C u) (1:R[X])
  let d:=literalOneDiagColumn a u
  have e (i : Fin 4) : mapColumn (evalRingHom a) (P i)=z i := by
    simpa only [P,z,coe_evalRingHom,eval_X,eval_C,map_one] using
      normalized_map (evalRingHom a) (X:R[X]) (C u) (1:R[X]) i
  have w (j : Fin 3) : cross (z 2) (z 3) j=0 := by
    change cross (normalized a u (1:R) 2) (normalized a u (1:R) 3) j=0
    rw [center_one_normalized_wedge_scale,center_one_side_cross_zero a u clean root j,mul_zero]
  obtain ⟨h₂,h₃⟩:=center_one_normalized_diagonal_euler a u
  have localRead (p p' : Segre.Col R) :
      a^2*(Segre.det p' (z 2) (z 3)+Segre.det p (d 2) (z 3)+
        Segre.det p (z 2) (d 3))=((16:R)*a^5)*centerOneA01Polar a u p := by
    rw [signed_pole_det a p p' _ _ _ _ _ _ w h₂ h₃]
    change (-(4:R)*a^3)*
      (Segre.det p (Y a (J a u) oneE02) (normalized a u (1:R) 3)-
       Segre.det p (normalized a u (1:R) 2) (Y a (W a u) oneE02))=_
    rw [normalized_two_one_scale,normalized_three_one_scale]
    simp only [centerOneA01Polar,Segre.det,scale]
    ring
  constructor
  · change a^2*(Segre.det (P 1) (P 2) (P 3)).derivative.eval a=_
    rw [det_diff,e 1,e 2,e 3]
    exact localRead (z 1) (d 1)
  · change a^2*(-Segre.det (P 0) (P 2) (P 3)).derivative.eval a=_
    rw [derivative_neg,eval_neg,det_diff,e 0,e 2,e 3]
    change a^2*(-(Segre.det (d 0) (z 2) (z 3)+Segre.det (z 0) (d 2) (z 3)+
      Segre.det (z 0) (z 2) (d 3)))=_
    linear_combination -(localRead (z 0) (d 0))

/-- Signed partial cancellation before passage to the residue,
with no nonvanishing assumptions on either remaining cofactor. -/
theorem center_one_raw_R01_euler_tangent_zero [IsDomain R] [CharZero R] (a u : R)
    (clean : u^2=1+2*u) (root : centerOneCubic u a=0) :
    a^2*(centerOneCofactorDiagPoly u 0).derivative.eval a+
        (centerOneCofactorRearPoly a u 0).derivative.eval 1=0 ∧
    a^2*(centerOneCofactorDiagPoly u 1).derivative.eval a+
        (centerOneCofactorRearPoly a u 1).derivative.eval 1=0 := by
  obtain ⟨g₀,g₁⟩:=center_one_diagonal_cofactor_signed a u clean root
  obtain ⟨v₀,v₁⟩:=center_one_cofactor_side_derivatives a u clean root
  constructor
  · rw [g₀,v₀]
    ring
  · rw [g₁,v₁]
    ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
