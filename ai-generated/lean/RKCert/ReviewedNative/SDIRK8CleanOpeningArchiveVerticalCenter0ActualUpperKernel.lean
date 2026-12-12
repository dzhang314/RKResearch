module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0MomentUpperKernel
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0FixedSideProjection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! Identify the six upper coefficients of the actual frozen
left kernel, using only the literal e23 right moment vectors.
The projection and kernel extraction never divide by a moving
clock or by any selected upper entry. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Sparse
open SmallProjectiveCubicCut IntegralWord ArchiveQ0
open ArchiveQ0.FrontSlot ArchiveQ0.ExteriorPencil ArchiveQ0.ExteriorPencil.NormalizedColumns
open VerticalCenter0Euler (fixedSideProjection fixed_side_projection_exterior)
open _root_.RKResearch.Certified.PolynomialRankOneConstantColumns (scale)

variable {R : Type*} [CommRing R]

def kernelUpper (K : Kernels R) : Fin 6→R :=
  ![K 0 1,K 0 2,K 0 3,K 1 2,K 1 3,K 2 3]

private def m2 : Vectors R := ![6720,1680,336,56]
private def m3 : Vectors R := ![1680,336,56,8]
private def m4 : Vectors R := ![336,56,8,1]

private theorem literal_right_23 (g : R) :
    (∀ i,wordBasis g [] i 2=m2 i) ∧
    (∀ i,wordBasis g [] i 3=m3 i) ∧
    (∀ i,wordBasis g [none] i 2=m3 i-g*m2 i) ∧
    (∀ i,wordBasis g [none] i 3=m4 i-g*m3 i) ∧
    (∀ i,wordBasis g [some 0] i 2=m2 i-3*m3 i) ∧
    (∀ i,wordBasis g [some 0] i 3=m3 i-4*m4 i) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals intro i
  all_goals fin_cases i
  all_goals norm_num [wordBasis,readTerminal,affine,basisMoment,mass,Nat.factorial,m2,m3,m4]

private theorem literal_exterior_23 (M K : Kernels R) :
    exteriorValue M K e23=
      ExteriorPencil.contract (fun i j=>K i j*(M i 2*M j 3-M i 3*M j 2)) := by
  unfold exteriorValue
  congr 1
  funext i j
  simp [pairPush,ExteriorPencil.contract,e23,view,wedge]

omit [CommRing R] in
private theorem col_ext (a b : Segre.Col R) (ha : a.a=b.a) (hb : a.b=b.b) (hc : a.c=b.c) :
    a=b := by
  cases a
  cases b
  simp_all

/-- The literal Y read applies this same calibrated moment
projection to an arbitrary kernel; six upper entries suffice. -/
theorem center_zero_e23_upper_moment_project (g : R) (K : Kernels R) :
    Y g K e23=zeroMomentCalibrate g (zeroMomentProjectUpper (kernelUpper K)) := by
  obtain ⟨a,b,c,d,e,f⟩:=literal_right_23 g
  apply col_ext
  · change exteriorValue (wordBasis g [none]) K e23=_
    simp only [literal_exterior_23,c,d]
    simp [ExteriorPencil.contract,zeroMomentCalibrate,zeroMomentDot,zeroMomentCalRow,
      zeroMomentProjectUpper,kernelUpper,m2,m3,m4]
    ring
  · change exteriorPolar (wordBasis g []) (wordBasis g [none]) K e23=_
    simp only [exteriorPolar,literal_exterior_23,addKernel,a,b,c,d]
    simp [ExteriorPencil.contract,zeroMomentCalibrate,zeroMomentDot,zeroMomentCalRow,
      zeroMomentProjectUpper,kernelUpper,m2,m3,m4]
    ring
  · change exteriorPolar (wordBasis g [some 0]) (wordBasis g [none]) K e23=_
    simp only [exteriorPolar,literal_exterior_23,addKernel,c,d,e,f]
    simp [ExteriorPencil.contract,zeroMomentCalibrate,zeroMomentDot,zeroMomentCalRow,
      zeroMomentProjectUpper,kernelUpper,m2,m3,m4]
    ring

/-- At the exact centered relation, the actual K agrees in all
upper slots with P wedge (0,K01,K02,K03). Lower slots need
not be inspected in any subsequent exterior contraction. -/
theorem actual_center_zero_projected_upper_kernel [IsDomain R] [CharZero R] (g u r s : R)
    (live : g≠0) (rel : fixedSideProjection g u (0:R) r s=⟨0,0,0⟩) :
    let K:=subKernel (scaleKernel r (J g u)) (scaleKernel s (W g u))
    kernelUpper K=kernelUpper (view (![1,-18,126,-336] : Vectors R)
      ![0,K 0 1,K 0 2,K 0 3]) := by
  let K:=subKernel (scaleKernel r (J g u)) (scaleKernel s (W g u))
  let W0:=Y g K e23
  have first : fixedSideProjection g u (0:R) r s=scale (16:R) W0 := by
    rw [fixed_side_projection_exterior,W_center_zero,Y_scale_right]
    simp only [W0,K,scale]
    congr 1 <;> ring
  have e : scale (16:R) W0=(⟨0,0,0⟩:Segre.Col R) := first.symm.trans rel
  have live16 : (16:R)≠0 := by norm_num
  have zeroW : W0=(⟨0,0,0⟩:Segre.Col R) := by
    apply col_ext
    · exact (mul_eq_zero.mp (congrArg Segre.Col.a e)).resolve_left live16
    · exact (mul_eq_zero.mp (congrArg Segre.Col.b e)).resolve_left live16
    · exact (mul_eq_zero.mp (congrArg Segre.Col.c e)).resolve_left live16
  have zeroP : zeroMomentCalibrate g (zeroMomentProjectUpper (kernelUpper K))=⟨0,0,0⟩ :=
    (center_zero_e23_upper_moment_project g K).symm.trans zeroW
  obtain ⟨h12,h13,h23⟩:=zero_moment_upper_kernel (kernelUpper K) (by norm_num)
    (zero_moment_calibration_injective_at_zero g _ live zeroP)
  have p12 : K 1 2= -18*K 0 2-126*K 0 1 := h12
  have p13 : K 1 3= -18*K 0 3+336*K 0 1 := h13
  have p23 : K 2 3=126*K 0 3+336*K 0 2 := h23
  change kernelUpper K=kernelUpper (view (![1,-18,126,-336] : Vectors R)
    ![0,K 0 1,K 0 2,K 0 3])
  funext i
  fin_cases i
  · simp [kernelUpper,view,wedge]
  · simp [kernelUpper,view,wedge]
  · simp [kernelUpper,view,wedge]
  · change K 1 2= -18*K 0 2-126*K 0 1
    exact p12
  · change K 1 3= -18*K 0 3-(-336)*K 0 1
    rw [p13]
    ring
  · change K 2 3=126*K 0 3-(-336)*K 0 2
    rw [p23]
    ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Sparse
