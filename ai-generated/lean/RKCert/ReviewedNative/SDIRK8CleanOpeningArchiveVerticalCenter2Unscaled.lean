module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNormalizedTableDegree
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveRawReducedPhysical
public import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! At the exact fixed center V=2, the last two normalized
columns both have their visible g^4. Remove this factor as a
polynomial identity, not by cancellation after specialization. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Cross
open SmallProjectiveCubicCut GradedPathHeight.MiddlePencil
open ArchiveQ0 ArchiveQ0.ExteriorPencil
open ArchiveQ0.ExteriorPencil.NormalizedColumns ArchiveQ0.ExteriorPencil.ConstantColumns
open NormalizedTable Polynomial
open _root_.RKResearch.Certified.PolynomialRankOneConstantColumns (scale)

variable {R S : Type*} [CommRing R] [CommRing S]

def e01 : Kernels R := view ![1,0,0,0] ![0,1,0,0]

def sideColumn (right : Bool) (g u : R) : Segre.Col R :=
  Y g (if right then W g u else J g u) e01

theorem W_center_two (g : R) : W g (2:R)=scaleKernel (-(64:R)*g^4) e01 := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [W,view,wedge,e01,rearHop,rearHead,a0,a1,a2,scaleKernel] <;> ring

private theorem twiceScale (a b : R) (p : Segre.Col R) :
    scale a (scale b p)=scale (a*b) p := by
  cases p
  simp [scale,mul_assoc]

theorem normalized_two_scale (g u : R) :
    normalized g u (2:R) 2=scale ((64:R)*g^4) (sideColumn false g u) := by
  change scale (-1) (Y g (J g u) (W g (2:R)))=
    scale ((64:R)*g^4) (Y g (J g u) e01)
  rw [W_center_two,Y_scale_right,twiceScale]
  congr 1
  ring

theorem normalized_three_scale (g u : R) :
    normalized g u (2:R) 3=scale (-(64:R)*g^4) (sideColumn true g u) := by
  change Y g (W g u) (W g (2:R))=scale (-(64:R)*g^4) (Y g (W g u) e01)
  rw [W_center_two,Y_scale_right]

private theorem e01_map (f : R→+*S) : mapKernel f e01=e01 := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [mapKernel,e01,view,wedge]

private theorem w_map (f : R→+*S) (g u : R) :
    mapKernel f (W g u)=W (f g) (f u) := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [W,view,wedge,mapKernel,rearHop,rearHead,a0,a1,a2,map_ofNat]

private theorem j_map (f : R→+*S) (g u : R) :
    mapKernel f (J g u)=J (f g) (f u) := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [J,view,wedge,mapKernel,scaleKernel,baseHop,reducedClock,map_ofNat]

theorem side_column_map (f : R→+*S) (right : Bool) (g u : R) :
    mapColumn f (sideColumn right g u)=sideColumn right (f g) (f u) := by
  cases right
  · simp [sideColumn,Y_map,e01_map,j_map]
  · simp [sideColumn,Y_map,e01_map,w_map]

theorem side_entry_map (f : R→+*S) (right : Bool) (g u : R) (j : Fin 3) :
    f (columnEntry (sideColumn right g u) j)=columnEntry (sideColumn right (f g) (f u)) j := by
  have e:=congrArg (fun p=>columnEntry p j) (side_column_map f right g u)
  fin_cases j <;> exact e

private theorem column_entry_scale (s : R) (c : Segre.Col R) (j : Fin 3) :
    columnEntry (scale s c) j=s*columnEntry c j := by
  fin_cases j <;> rfl

section Degree
variable [IsDomain R] [CharZero R]

private theorem small_degree_from_scale (c : R) (p : R[X]) (live : c≠0)
    (deg : ((C c*X^4)*p).natDegree≤10) : p.natDegree≤6 := by
  by_cases hp : p=0
  · simp [hp]
  have nz : C c*(X:R[X])^4≠0:=mul_ne_zero (C_ne_zero.mpr live) (pow_ne_zero _ X_ne_zero)
  rw [natDegree_mul nz hp,natDegree_C_mul_X_pow 4 c live] at deg
  omega

theorem side_entry_degree (b : Bool) (u : R) (j : Fin 3) :
    (columnEntry (sideColumn b (X:R[X]) (C u)) j).natDegree≤6 := by
  have e2 : (2:R[X])=C (2:R) := (map_ofNat (C:R→+*R[X]) 2).symm
  cases b
  · have e:=congrArg (fun x=>columnEntry x j) (normalized_two_scale (X:R[X]) (C u))
    rw [e2,column_entry_scale,←map_ofNat (C:R→+*R[X]) 64] at e
    change normalizedEntry X (C u) (C (2:R)) 2 j=_ at e
    have d:=normalized_entry_degree u (2:R) 2 j
    rw [e] at d
    exact small_degree_from_scale 64 _ (by norm_num) d
  · have e:=congrArg (fun x=>columnEntry x j) (normalized_three_scale (X:R[X]) (C u))
    rw [e2,column_entry_scale,←map_ofNat (C:R→+*R[X]) 64,← map_neg] at e
    change normalizedEntry X (C u) (C (2:R)) 3 j=_ at e
    have d:=normalized_entry_degree u (2:R) 3 j
    rw [e] at d
    exact small_degree_from_scale (-64) _ (by norm_num) d

end Degree

def cross (a b : Segre.Col R) : Fin 3→R :=
  ![a.a*b.b-a.b*b.a,a.a*b.c-a.c*b.a,a.b*b.c-a.c*b.b]

def contractCross (a : Segre.Col R) (w : Fin 3→R) : R :=
  a.a*w 2-a.b*w 1+a.c*w 0

theorem det_as_cross (a b c : Segre.Col R) :
    Segre.det a b c=contractCross a (cross b c) := by
  simp [Segre.det,contractCross,cross]
  ring

theorem cross_scale (s t : R) (a b : Segre.Col R) (j : Fin 3) :
    cross (scale s a) (scale t b) j=(s*t)*cross a b j := by
  fin_cases j <;> simp [cross,scale] <;> ring

theorem raw_R01_of_cross_factor (g u d : R) (q : Fin 3→R)
    (fit : ∀j,cross (sideColumn false g u) (sideColumn true g u) j=d*q j) :
    ∃ p0 p1 : R,archiveRawNormalizedR g u (2:R) 0=d*p0 ∧
      archiveRawNormalizedR g u (2:R) 1=d*p1 := by
  let w:=((64:R)*g^4)*(-(64:R)*g^4)
  have h (j : Fin 3) :
      cross (normalized g u (2:R) 2) (normalized g u (2:R) 3) j=w*(d*q j) := by
    rw [normalized_two_scale,normalized_three_scale,cross_scale,fit j]
  refine ⟨w*contractCross (normalized g u (2:R) 1) q,
    -(w*contractCross (normalized g u (2:R) 0) q),?_,?_⟩
  · change Segre.det (normalized g u (2:R) 1) (normalized g u (2:R) 2)
      (normalized g u (2:R) 3)=_
    rw [det_as_cross,contractCross,h 0,h 1,h 2]
    simp only [contractCross]
    ring
  · change -Segre.det (normalized g u (2:R) 0) (normalized g u (2:R) 2)
      (normalized g u (2:R) 3)=_
    rw [det_as_cross,contractCross,h 0,h 1,h 2]
    simp only [contractCross]
    ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Cross
