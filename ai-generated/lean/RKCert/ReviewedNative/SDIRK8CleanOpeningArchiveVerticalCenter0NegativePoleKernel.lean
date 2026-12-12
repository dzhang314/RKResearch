module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0PositivePoleRead
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0PositivePoleRead
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNormalizedColumns
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveConstantColumns
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0MomentPolarEuler
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! The negative right slot as an exact extension of the
moment rule. Use the same upper contraction on the actual
left kernel. The synthetic two-column moment matrix is never
claimed to be an extra physical slot or an actual deck column. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Euler
open SmallProjectiveCubicCut IntegralWord ArchiveQ0 ArchiveQ0.FrontSlot
open ArchiveQ0.ExteriorPencil ArchiveQ0.ExteriorPencil.NormalizedColumns
open ArchiveQ0.ExteriorPencil.ConstantColumns
open VerticalCenter0Sparse (kernelUpper)
open _root_.RKResearch.Certified.PolynomialRankOneConstantColumns (scale)

variable {R S : Type*} [CommRing R] [CommRing S]

def rightMVector (n : ℕ) : Vectors R := fun i=>(mass (i.val+n):R)
def rightTVector (g : R) (n : ℕ) : Vectors R :=
  fun i=>rightMVector (n+1) i-g*rightMVector n i
def rightLVector (n : ℕ) : Vectors R :=
  fun i=>rightMVector n i-(n:R)*rightMVector (n+1) i

def negativeWord (F : ℕ→Vectors R) : Kernels R :=
  fun i j=>if j=2 then F 0 i else F 4 i

omit [CommRing R] in
private theorem neg_two (F : ℕ→Vectors R) (i : Fin 4) :
    negativeWord F i 2=F 0 i := by simp [negativeWord]
omit [CommRing R] in
private theorem neg_three (F : ℕ→Vectors R) (i : Fin 4) :
    negativeWord F i 3=F 4 i := by simp [negativeWord]

private theorem right_t_dot (g : R) (p : Vectors R) (n : ℕ) :
    dotFour p (rightTVector g n)=shiftedRightT g p n := by
  simp only [rightTVector,rightMVector,shiftedRightT,shiftedRightMoment,dotFour]
  ring
private theorem right_l_dot (p : Vectors R) (n : ℕ) :
    dotFour p (rightLVector n)=shiftedRightL p n := by
  simp only [rightLVector,rightMVector,shiftedRightL,shiftedRightMoment,dotFour]
  ring
private theorem right_m_dot (p : Vectors R) (n : ℕ) :
    dotFour p (rightMVector n)=shiftedRightMoment p n := rfl

def negativeBoundaryPolar (g : R) (K : Kernels R) : Segre.Col R :=
  let t:=negativeWord (rightTVector g)
  let m:=negativeWord (rightMVector (R:=R))
  let l:=negativeWord (rightLVector (R:=R))
  let q:=positiveRightWedge 2 3
  ⟨exteriorValue t K q,exteriorPolar m t K q,exteriorPolar l t K q⟩

/-- It is the honest shifted-index (0,4) moment polar on a
decomposable left kernel. -/
theorem negative_boundary_polar_wedge (g : R) (p q : Vectors R) :
    negativeBoundaryPolar g (view p q)=shiftedRightPolar g p q 0 4 := by
  apply positive_col_eq
  · simp only [negativeBoundaryPolar,exterior_basis_right _ _ _ 2 3 (by decide),neg_two,neg_three,
      right_t_dot,shiftedRightPolar,rightMomentBracket]
  · simp only [negativeBoundaryPolar,exteriorPolar,exterior_basis_right _ _ _ 2 3 (by decide),
      euler_add_slot,neg_two,neg_three,right_t_dot,right_m_dot,shiftedRightPolar,rightMomentBracket]
    ring
  · simp only [negativeBoundaryPolar,exteriorPolar,exterior_basis_right _ _ _ 2 3 (by decide),
      euler_add_slot,neg_two,neg_three,right_t_dot,right_l_dot,shiftedRightPolar,rightMomentBracket]
    ring

theorem negative_boundary_polar_frozen (g r s : R) (L K : Kernels R) :
    negativeBoundaryPolar g (subKernel (scaleKernel r L) (scaleKernel s K))=
      subColumn (scale r (negativeBoundaryPolar g L)) (scale s (negativeBoundaryPolar g K)) := by
  simp only [negativeBoundaryPolar,exteriorPolar,value_sub_left,value_scale_left,subColumn,scale]
  congr 1 <;> ring

theorem negative_boundary_polar_upper (g : R) (L K : Kernels R) (h : kernelUpper L=kernelUpper K) :
    negativeBoundaryPolar g L=negativeBoundaryPolar g K := by
  have z01 : L 0 1=K 0 1:=congrFun h (0:Fin 6)
  have z02 : L 0 2=K 0 2:=congrFun h (1:Fin 6)
  have z03 : L 0 3=K 0 3:=congrFun h (2:Fin 6)
  have z12 : L 1 2=K 1 2:=congrFun h (3:Fin 6)
  have z13 : L 1 3=K 1 3:=congrFun h (4:Fin 6)
  have z23 : L 2 3=K 2 3:=congrFun h (5:Fin 6)
  simp only [negativeBoundaryPolar,exteriorPolar,exteriorValue,contract,z01,z02,z03,z12,z13,z23]

private theorem negative_word_map (f : R→+*S) (P : ℕ→Vectors R) (Q : ℕ→Vectors S)
    (h : ∀ n i,f (P n i)=Q n i) :
    mapKernel f (negativeWord P)=negativeWord Q := by
  funext i j
  by_cases t : j=2 <;> simp [mapKernel,negativeWord,t,h]

theorem negative_boundary_polar_map (f : R→+*S) (g : R) (p : Kernels R) :
    mapColumn f (negativeBoundaryPolar g p)=negativeBoundaryPolar (f g) (mapKernel f p) := by
  have t : mapKernel f (negativeWord (rightTVector g))=negativeWord (rightTVector (f g)) :=
    negative_word_map f _ _ (by intro n i; simp only [rightTVector,rightMVector,map_sub,map_mul,map_natCast])
  have m : mapKernel f (negativeWord (rightMVector (R:=R)))=negativeWord (rightMVector (R:=S)) :=
    negative_word_map f _ _ (by intro n i; exact map_natCast f _)
  have l : mapKernel f (negativeWord (rightLVector (R:=R)))=negativeWord (rightLVector (R:=S)) :=
    negative_word_map f _ _ (by intro n i; simp only [rightLVector,rightMVector,map_sub,map_mul,map_natCast])
  have q : mapKernel f (positiveRightWedge (R:=R) 2 3)=positiveRightWedge 2 3 := by
    funext i j
    fin_cases i <;> fin_cases j <;> simp [mapKernel,positiveRightWedge,view,wedge]
  simp only [negativeBoundaryPolar,mapColumn,exteriorValue_map,exteriorPolar_map,t,m,l,q]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Euler
