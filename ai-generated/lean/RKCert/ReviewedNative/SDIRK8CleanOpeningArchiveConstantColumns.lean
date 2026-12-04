module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNormalizedColumns
public import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! After the visible column factors are removed, setting the
diagonal variable to zero leaves one common exterior direction.
This links the calibrated cofactors to the generic polynomial
factor theorem, with the reflected rear slots kept explicit. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.ArchiveQ0.ExteriorPencil.ConstantColumns
open SmallProjectiveCubicCut IntegralWord FrontSlot NormalizedColumns Polynomial
open _root_.RKResearch.Certified.PolynomialRankOneConstantColumns
open _root_.RKResearch.Certified.PolynomialFourColumnGuard

variable {R S : Type*} [CommRing R] [CommRing S]

def mapKernel (f : R→+*S) (m : Kernels R) : Kernels S := fun i j=>f (m i j)

def mapColumn (f : R→+*S) (a : Segre.Col R) : Segre.Col S :=
  ⟨f a.a,f a.b,f a.c⟩

private theorem read_map (f : R→+*S) (g : R) (w : List (Option (Pair R)))
    (t : ℕ→R) (j : ℕ) :
    f (readTerminal g w t j)=readTerminal (f g) (w.map (mapOp f)) (fun k=>f (t k)) j := by
  induction w generalizing j with
  | nil => rfl
  | cons o w ih =>
    cases o with
    | none => simp only [readTerminal,List.map_cons,mapOp,map_sub,map_mul,ih]
    | some p =>
      cases p
      simp only [readTerminal,List.map_cons,mapOp,map_sub,map_mul,map_natCast,ih]

private theorem map_affine_list (f : R→+*S) (w : List (Option R)) :
    (w.map affine).map (mapOp f)=(w.map (Option.map f)).map affine := by
  simp only [List.map_map]
  congr 1
  funext a
  cases a <;> simp [affine,mapOp]

theorem wordBasis_map (f : R→+*S) (g : R) (w : List (Option R)) (i j : Fin 4) :
    f (wordBasis g w i j)=wordBasis (f g) (w.map (Option.map f)) i j := by
  have moment_map : (fun k=>f (basisMoment j k)) = (basisMoment j : ℕ→S) := by
    funext k
    simp only [basisMoment,map_natCast]
  unfold wordBasis
  rw [read_map,map_affine_list,moment_map]

private theorem contract_map (f : R→+*S) (m : Kernels R) :
    f (contract m)=contract (mapKernel f m) := by
  simp only [contract,mapKernel,map_add]

private theorem pairPush_map (f : R→+*S) (m q : Kernels R) (i j : Fin 4) :
    f (pairPush m q i j)=pairPush (mapKernel f m) (mapKernel f q) i j := by
  simp only [pairPush,contract_map]
  congr 1
  funext k l
  simp only [mapKernel,wedge,map_mul,map_sub]

private theorem exteriorValue_map (f : R→+*S) (m p q : Kernels R) :
    f (exteriorValue m p q)=exteriorValue (mapKernel f m) (mapKernel f p) (mapKernel f q) := by
  simp only [exteriorValue,contract_map]
  congr 1
  funext i j
  simp only [mapKernel,map_mul,pairPush_map]

private theorem exteriorPolar_map (f : R→+*S) (m t p q : Kernels R) :
    f (exteriorPolar m t p q)=
      exteriorPolar (mapKernel f m) (mapKernel f t) (mapKernel f p) (mapKernel f q) := by
  have h : mapKernel f (addKernel m t)=addKernel (mapKernel f m) (mapKernel f t) := by
    funext i j
    exact map_add f _ _
  simp only [exteriorPolar,map_sub,exteriorValue_map,h]

theorem Y_map (f : R→+*S) (g : R) (p q : Kernels R) :
    mapColumn f (Y g p q)=Y (f g) (mapKernel f p) (mapKernel f q) := by
  have h0 : mapKernel f (wordBasis g [])=wordBasis (f g) [] := by
    funext i j
    exact wordBasis_map f g [] i j
  have h1 : mapKernel f (wordBasis g [none])=wordBasis (f g) [none] := by
    funext i j
    exact wordBasis_map f g [none] i j
  have h2 : mapKernel f (wordBasis g [some 0])=wordBasis (f g) [some 0] := by
    funext i j
    simpa only [mapKernel,List.map_cons,List.map_nil,Option.map_some,map_zero] using
      wordBasis_map f g [some 0] i j
  simp only [mapColumn,Y, exteriorValue_map,exteriorPolar_map,h0,h1,h2]

private theorem W_map (f : R→+*S) (g x : R) :
    mapKernel f (W g x)=W (f g) (f x) := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [W,view,wedge,mapKernel,rearHop,rearHead,a0,a1,a2,map_ofNat]

private theorem J_map (f : R→+*S) (g x : R) :
    mapKernel f (J g x)=J (f g) (f x) := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [J,view,wedge,mapKernel,scaleKernel,baseHop,reducedClock,map_ofNat]

private theorem scale_map (f : R→+*S) (s : R) (a : Segre.Col R) :
    mapColumn f (scale s a)=scale (f s) (mapColumn f a) := by
  simp only [mapColumn,scale,map_mul]

theorem normalized_map (f : R→+*S) (g u v : R) (i : Fin 4) :
    mapColumn f (normalized g u v i)=normalized (f g) (f u) (f v) i := by
  fin_cases i <;> simp [normalized,scale_map,Y_map,W_map,J_map]

def basisTwo : Vectors R := ![0,0,1,0]
def basisThree : Vectors R := ![0,0,0,1]
def e23 : Kernels R := view basisTwo basisThree

def wScale (x : R) := -(a2 x)^2
def jScale (x : R) := -4*(x-2)

private theorem W_at_zero (x : R) : W 0 x=scaleKernel (wScale x) e23 := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [W,view,wedge,rearHop,rearHead,a0,a1,a2,scaleKernel,wScale,e23,basisTwo,basisThree] <;> ring

private theorem J_at_zero (x : R) : J 0 x=scaleKernel (jScale x) e23 := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    (simp [J,view,wedge,baseHop,reducedClock,scaleKernel,jScale,e23,basisTwo,basisThree])
  ring

def constantLine : Segre.Col R := Y 0 e23 e23
def constantScales (u v : R) : Fin 4→R :=
  ![jScale u*jScale v,-(wScale u*jScale v),-(jScale u*wScale v),wScale u*wScale v]

private theorem scale_scale (a b : R) (z : Segre.Col R) :
    scale a (scale b z)=scale (a*b) z := by
  simp only [scale,mul_assoc]

theorem normalized_at_zero (u v : R) (i : Fin 4) :
    normalized 0 u v i=scale (constantScales u v i) constantLine := by
  fin_cases i <;> simp [normalized,constantScales,constantLine,W_at_zero,J_at_zero,
    Y_scale_left,Y_scale_right,scale_scale,mul_comm]

/-- All four normalized polynomial columns have constant term on
one common line, with explicit scalar multipliers. -/
theorem constant_normalized (u v : R) (i : Fin 4) :
    constant (normalized (X:R[X]) (C u) (C v) i)=
      scale (constantScales u v i) constantLine := by
  let z:=normalized (X:R[X]) (C u) (C v) i
  have e:=normalized_map (evalRingHom (0:R)) (X:R[X]) (C u) (C v) i
  have h : mapColumn (evalRingHom (0:R)) z=constant z := by
    simp only [mapColumn,constant,coe_evalRingHom,←coeff_zero_eq_eval_zero]
  change mapColumn (evalRingHom (0:R)) z=_ at e
  rw [h] at e
  simpa only [z,coe_evalRingHom,eval_X,eval_C,normalized_at_zero] using e

private theorem cofactors_archive (g u v : R) :
    cofactors (archiveColumns g u v)=archivedRawClockCofactors g u v := by
  funext i
  fin_cases i <;> rfl

noncomputable def polynomialQuotient (u v : R) : Fin 4→R[X] :=
  let U:=C u
  let V:=C v
  let z:=normalized (X:R[X]) U V
  undo (cut X U) (cut X V)
    (residualCofactors X (rearGuard U) (rearGuard V) (shiftedWitness z))

/-- The parametric ring-level join. Reflecting the rear slots is
the only retained physical premise; there is no clean or unit
assumption. The polynomial quotient uses coefficient shifts. -/
theorem archive_polynomial_cofactor_factor (u v : R)
    (rear : RearSlots (X:R[X]) (C u) (C v)) (i : Fin 4) :
    archivedRawClockCofactors (X:R[X]) (C u) (C v) i=
      (X^4*rearGuard (C u)*rearGuard (C v))*polynomialQuotient u v i := by
  have h:=four_cofactor_factor (archiveColumns (X:R[X]) (C u) (C v))
    (normalized X (C u) (C v)) (cut X (C u)) (cut X (C v))
    (rearGuard (C u)) (rearGuard (C v)) (constantScales u v) constantLine
    (archive_normalized_columns X (C u) (C v) rear) (constant_normalized u v) i
  simpa only [cofactors_archive,polynomialQuotient] using h

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.ArchiveQ0.ExteriorPencil.ConstantColumns
