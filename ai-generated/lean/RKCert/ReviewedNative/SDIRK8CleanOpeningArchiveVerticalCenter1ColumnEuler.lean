module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1MomentEuler
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1MomentCofactors
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0CandidateSideTwoJet
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0FrozenDiagonalPole
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveConstantColumns
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! The genuine diagonal partials of the normalized center-one
side columns. The right kernel contributes its exact signed
quadratic scale, shifting the three Euler weights by 2. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
open Polynomial SmallProjectiveCubicCut ArchiveQ0 ArchiveQ0.FrontSlot
open ArchiveQ0.ExteriorPencil ArchiveQ0.ExteriorPencil.NormalizedColumns
open ArchiveQ0.ExteriorPencil.ConstantColumns (Y_map normalized_map mapColumn mapKernel scale_map)
open VerticalCenter0Euler (sideLeftP sideLeftQ actualSideFront side_front_at_X read_side_eval
  homogeneous3_euler homogeneous2_euler)
open _root_.RKResearch.Certified.PolynomialRankOneConstantColumns (scale)

variable {R S : Type*} [CommRing R] [CommRing S]

def oneSideEulerWeight (P : Segre.Col R) : Segre.Col R :=
  ⟨14*P.a,13*P.b,14*P.c⟩

noncomputable def literalOneDiagColumn (a u : R) (i : Fin 4) : Segre.Col R :=
  let P:=normalized (X:R[X]) (C u) (1:R[X]) i
  ⟨P.a.derivative.eval a,P.b.derivative.eval a,P.c.derivative.eval a⟩

private noncomputable def mulXDerivative (P : Segre.Col R[X]) : Segre.Col R[X] :=
  ⟨X*P.a.derivative,X*P.b.derivative,X*P.c.derivative⟩

private def sideIndex (right : Bool) : Fin 4 := if right then 3 else 2
private def sideCoefficient (right : Bool) : R := if right then -4 else 4

private theorem scaled_square_euler (s : R) (n A B : R[X])
    (h : X*A.derivative=n*A-B) :
    X*((C s*X^2)*A).derivative=(n+2)*((C s*X^2)*A)-(C s*X^2)*B := by
  rw [derivative_mul,derivative_C_mul_X_sq,map_mul,
    show C (2:R)=(2:R[X]) from map_ofNat (C : R→+*R[X]) 2]
  linear_combination (C s*X^2)*h

private theorem slot_euler (right : Bool) (u : R) :
    let P:=normalized (X:R[X]) (C u) (1:R[X]) (sideIndex right)
    let B:=Y (X:R[X]) (actualSideFront right X (C u)) oneE02
    mulXDerivative P=
      subColumn (oneSideEulerWeight P) (scale (C (sideCoefficient right:R)*X^2) B) := by
  have h := center_one_Y_euler_polar (sideLeftP right u) (sideLeftQ right u)
    (homogeneous3_euler _) (homogeneous2_euler _)
  dsimp only at h ⊢
  rw [side_front_at_X] at h
  have p : normalized (X:R[X]) (C u) (1:R[X]) (sideIndex right)=
      scale (C (sideCoefficient right:R)*X^2)
        (Y (X:R[X]) (actualSideFront right X (C u)) e12) := by
    cases right
    · change normalized (X:R[X]) (C u) 1 2=
        scale (C (4:R)*X^2) (Y (X:R[X]) (J X (C u)) e12)
      rw [normalized_two_one_scale,map_ofNat]
    · change normalized (X:R[X]) (C u) 1 3=
        scale (C (-(4:R))*X^2) (Y (X:R[X]) (W X (C u)) e12)
      rw [normalized_three_one_scale,map_neg,map_ofNat]
  obtain ⟨ha,hb,hc⟩:=h
  rw [p]
  simp only [mulXDerivative,subColumn,oneSideEulerWeight,scale]
  congr 1
  · simpa only [show (12:R[X])+2=14 by ring] using scaled_square_euler _ 12 _ _ ha
  · simpa only [show (11:R[X])+2=13 by ring] using scaled_square_euler _ 11 _ _ hb
  · simpa only [show (12:R[X])+2=14 by ring] using scaled_square_euler _ 12 _ _ hc

private theorem eval_e02 (a : R) : mapKernel (evalRingHom a) (oneE02 : Kernels R[X])=oneE02 := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [mapKernel,oneE02,view,wedge]

private theorem map_sub_col (f : R→+*S) (a b : Segre.Col R) :
    mapColumn f (subColumn a b)=subColumn (mapColumn f a) (mapColumn f b) := by
  simp only [mapColumn,subColumn,map_sub]

private theorem map_euler_weight (f : R→+*S) (p : Segre.Col R) :
    mapColumn f (oneSideEulerWeight p)=oneSideEulerWeight (mapColumn f p) := by
  simp only [mapColumn,oneSideEulerWeight,map_mul,map_ofNat]

private theorem actual_slot_euler (right : Bool) (a u : R) :
    let i:=sideIndex right
    scale a (literalOneDiagColumn a u i)=
      subColumn (oneSideEulerWeight (normalized a u (1:R) i))
        (scale ((sideCoefficient right:R)*a^2) (Y a (actualSideFront right a u) oneE02)) := by
  let f : R[X]→+*R:=evalRingHom a
  let B:=Y (X:R[X]) (actualSideFront right X (C u)) oneE02
  let P:=normalized (X:R[X]) (C u) (1:R[X]) (sideIndex right)
  have pe : mapColumn f P=normalized a u (1:R) (sideIndex right) := by
    simpa only [P,f,coe_evalRingHom,eval_C,eval_X,map_one] using
      normalized_map f (X:R[X]) (C u) (1:R[X]) (sideIndex right)
  have be : mapColumn f B=Y a (actualSideFront right a u) oneE02 := by
    change mapColumn f (Y (X:R[X]) (actualSideFront right X (C u)) oneE02)=_
    rw [←side_front_at_X right u]
    exact read_side_eval right a u _ _ (eval_e02 a)
  have se : f (C (sideCoefficient right:R)*X^2)=(sideCoefficient right:R)*a^2 := by
    simp only [f,coe_evalRingHom,eval_mul,eval_pow,eval_C,eval_X]
  have h : mulXDerivative P=
      subColumn (oneSideEulerWeight P) (scale (C (sideCoefficient right:R)*X^2) B) :=
    slot_euler right u
  have e:=congrArg (mapColumn f) h
  rw [map_sub_col,map_euler_weight,scale_map,pe,be,se] at e
  change scale a (literalOneDiagColumn a u (sideIndex right))=_
  simpa only [P,f,mapColumn,mulXDerivative,literalOneDiagColumn,scale,
    coe_evalRingHom,eval_mul,eval_X] using e

/-- The two signs agree with the original column order:
column 2 has a positive e12 factor, and column 3 a negative one. -/
theorem center_one_normalized_diagonal_euler (a u : R) :
    scale a (literalOneDiagColumn a u 2)=
      subColumn (oneSideEulerWeight (normalized a u 1 2))
        (scale (4*a^2) (Y a (J a u) oneE02)) ∧
    scale a (literalOneDiagColumn a u 3)=
      subColumn (oneSideEulerWeight (normalized a u 1 3))
        (scale (-(4:R)*a^2) (Y a (W a u) oneE02)) :=
  ⟨actual_slot_euler false a u,actual_slot_euler true a u⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
