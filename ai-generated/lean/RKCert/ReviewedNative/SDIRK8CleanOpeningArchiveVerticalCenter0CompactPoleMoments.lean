module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0ActualThreePoleDeterminant
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0ActualUpperKernel
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0ThreeMomentPolars
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! Lower the two actual stencil columns to three shared moments
of the actual upper-kernel vector. No coefficient tape, model
evaluation or determinant nonvanishing appears here. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Euler
open SmallProjectiveCubicCut IntegralWord ArchiveQ0 ArchiveQ0.FrontSlot
open ArchiveQ0.ExteriorPencil ArchiveQ0.ExteriorPencil.NormalizedColumns
open VerticalCenter0Head (zeroE13)
open VerticalCenter0Model (centerZeroCubic)
open VerticalCenter0Sparse
open _root_.RKResearch.Certified.PolynomialRankOneConstantColumns (add scale)

variable {R : Type*} [CommRing R]

/-- No residue-field arithmetic is needed to cancel the exact
center in the upper-kernel proof: a zero root forces 7=0. -/
theorem exact_clean_center_zero_cubic_live [CharZero R] (a u : R)
    (clean : u^2=1+2*u) (root : centerZeroCubic u a=0) : a≠0 := by
  intro az
  have h : (111:R)*u-268=0 := by simpa [az,centerZeroCubic] using root
  have nz : (7:R)≠0 := by norm_num
  apply nz
  linear_combination (111:R)^2*clean-(111*u+46)*h

def compactCenterZeroQ (a u r s : R) : Vectors R :=
  ![0,a^4*(r*J 1 u 0 1-s*W 1 u 0 1),
    a^3*(r*J 1 u 0 2-s*W 1 u 0 2),
    a^2*(r*J 1 u 0 3-s*W 1 u 0 3)]

theorem compact_center_zero_Q_eq_actual (a u r s : R) :
    let K:=subKernel (scaleKernel r (J a u)) (scaleKernel s (W a u))
    (![(0:R),K 0 1,K 0 2,K 0 3] : Vectors R)=compactCenterZeroQ a u r s := by
  funext i
  fin_cases i <;>
    simp [compactCenterZeroQ,subKernel,scaleKernel,J,W,view,wedge,rearHop,rearHead,baseHop,
      reducedClock,a0,a1,a2] <;> ring

def compactCenterZeroB (a y z : R) : Segre.Col R :=
  scale 2016 (projectedMomentPair (upperMomentThree a y z) a (-1) (-1))

def compactCenterZeroE (a x y z : R) : Segre.Col R :=
  scale 2016 (add
    (projectedMomentPair (upperMomentThree a y z) (-400*a^2+220*a-9) (400*a-180) (400*a-171))
    (projectedMomentPair (upperMomentTwo a x y) (40*a^2-11*a) (9-40*a) (9-38*a)))

private theorem actual_13_wedge : (zeroE13 : Kernels R)=positiveRightWedge 1 3 := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [zeroE13,positiveRightWedge,view,wedge]

private theorem sub_column_as_add (p q : Segre.Col R) :
    subColumn p q=add p (scale (-1) q) := by
  simp only [subColumn,add,scale,neg_one_mul,sub_eq_add_neg]

/-- Both columns of the compact scalar determinant are
synonymous with the actual frozen normalized exterior read.
The upper rank-one decomposition is made only at the exact
centered relation in the characteristic-zero domain. -/
theorem actual_center_zero_compact_projected_poles [IsDomain R] [CharZero R] (a u r s : R)
    (live : a≠0) (rel : fixedSideProjection a u (0:R) r s=⟨0,0,0⟩) :
    let q:=compactCenterZeroQ a u r s
    let x:=shiftedRightMoment q 3
    let y:=shiftedRightMoment q 4
    let z:=shiftedRightMoment q 5
    actualThirdHeadB a u r s=compactCenterZeroB a y z ∧
      actualThirdHeadE a u r s=compactCenterZeroE a x y z := by
  let K:=subKernel (scaleKernel r (J a u)) (scaleKernel s (W a u))
  let P : Vectors R:=projectedMomentFixed
  let Q:=compactCenterZeroQ a u r s
  have front : kernelUpper K=kernelUpper (view P Q) := by
    have h:=actual_center_zero_projected_upper_kernel a u r s live rel
    have q : (![0,K 0 1,K 0 2,K 0 3] : Vectors R)=Q :=
      compact_center_zero_Q_eq_actual a u r s
    change kernelUpper K=kernelUpper (view P (![0,K 0 1,K 0 2,K 0 3] : Vectors R)) at h
    rw [q] at h
    exact h
  have pos (j k : Fin 4) (lt : j<k) :
      Y a K (positiveRightWedge j k)=shiftedRightPolar a P Q (j.val+1) (k.val+1) :=
    (Y_upper_entries_congr a K (view P Q) _ _ front rfl).trans (Y_positive_pole_as_shifted a P Q j k lt)
  have neg : negativeBoundaryPolar a K=shiftedRightPolar a P Q 0 4 :=
    (negative_boundary_polar_upper a K (view P Q) front).trans (negative_boundary_polar_wedge a P Q)
  have B : actualThirdHeadB a u r s=shiftedRightPolar a P Q 2 4 := by
    change Y a K zeroE13=_
    rw [actual_13_wedge]
    exact pos 1 3 (by decide)
  refine ⟨?_,?_⟩
  · rw [B]
    exact projected_first_polar_three_moments a Q
  · change centerZeroThirdDirection a (Y a K (positiveRightWedge 0 3))
      (Y a K (positiveRightWedge 1 2)) (Y a K (positiveRightWedge 0 2))
      (negativeBoundaryPolar a K)=_
    rw [pos 0 3 (by decide),pos 1 2 (by decide),pos 0 2 (by decide),neg]
    simp only [centerZeroThirdDirection,sub_column_as_add]
    exact projected_third_deviation_three_moments a Q

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Euler
