module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNormalizedColumns
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! Two signed scalar assemblies for the projected cubic head.
All hypotheses concern already separated stencil reads. This
layer is valid over any commutative ring, even at a=0. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Euler
open SmallProjectiveCubicCut
open ArchiveQ0.ExteriorPencil.NormalizedColumns (subColumn)
open _root_.RKResearch.Certified.PolynomialRankOneConstantColumns (add scale)

variable {R : Type*} [CommRing R]

def centerZeroThirdDirection (g : R) (p03 p12 p02 pN3 : Segre.Col R) : Segre.Col R :=
  add (scale 9 (subColumn p03 p12)) (scale (2*g) (subColumn p02 pN3))

def centerZeroThirdGap (g : R) (B p03 p12 p02 pN3 : Segre.Col R) : Segre.Col R :=
  add (scale (-12*g) B) (scale (g^2) (centerZeroThirdDirection g p03 p12 p02 pN3))

omit [CommRing R] in
private theorem third_col_eq (x y : Segre.Col R) (a : x.a=y.a) (b : x.b=y.b) (c : x.c=y.c) : x=y := by
  cases x
  cases y
  simp_all

/-- Match the cleared actual rear stencil against the Euler
transport when the exact central term has already vanished.
The negative column's coefficient is -2, not zero. -/
theorem center_zero_rear_third_gap_of_zero_transport (g v σ : R)
    (L A B p03 p12 p02 pN3 : Segre.Col R)
    (rear : scale 4 L=scale σ
      (add (scale 4 A) (add (scale (4*g*(v-v^3)) B)
        (add (scale (g^2*(2*v^2+3*v^3)) p03)
          (add (scale (g^2*(2*v^2-3*v^3)) p12) (scale (2*g^3*v^3) p02))))))
    (euler : add (scale 6 A) (add (scale (6*v*g) B)
      (add (scale (3*v^2*g^2) (add p03 p12))
        (scale (v^3*g^3) (add pN3 (scale 2 p02)))))=⟨0,0,0⟩) :
    scale 12 L=scale (σ*v^3) (centerZeroThirdGap g B p03 p12 p02 pN3) := by
  have ar:=congrArg Segre.Col.a rear
  have br:=congrArg Segre.Col.b rear
  have cr:=congrArg Segre.Col.c rear
  have ae:=congrArg Segre.Col.a euler
  have be:=congrArg Segre.Col.b euler
  have ce:=congrArg Segre.Col.c euler
  apply third_col_eq
  · simp only [centerZeroThirdGap,centerZeroThirdDirection,subColumn,add,scale] at ar ae ⊢
    linear_combination 3*ar+2*σ*ae
  · simp only [centerZeroThirdGap,centerZeroThirdDirection,subColumn,add,scale] at br be ⊢
    linear_combination 3*br+2*σ*be
  · simp only [centerZeroThirdGap,centerZeroThirdDirection,subColumn,add,scale] at cr ce ⊢
    linear_combination 3*cr+2*σ*ce

/-- Both third-order corrections proportional to the first
diagonal column disappear by alternation before any division.
The signed determinant calibrator is -256a. -/
theorem center_zero_third_head_signed_determinant (a : R) (p q₂ q₃ B E C : Segre.Col R)
    (first : scale a p=scale (-16) B)
    (third : scale 12 q₃=scale 16 (add (scale (-12*a) B) (scale (a^2) E)))
    (bump : q₃=add q₂ (scale (a^4) p)) :
    12*Segre.det p q₂ C=(-256*a)*Segre.det B E C := by
  have keep : Segre.det p q₃ C=Segre.det p q₂ C := by
    rw [bump]
    simp only [Segre.det,add,scale]
    ring
  rw [←keep]
  calc
    _=Segre.det p (scale 12 q₃) C := by simp only [Segre.det,scale]; ring
    _=Segre.det p (add (scale (-192*a) B) (scale (16*a^2) E)) C := by
      rw [third]
      congr 1
      simp only [add,scale]
      congr 1 <;> ring
    _=Segre.det p (add (scale (12*a) (scale a p)) (scale (16*a^2) E)) C := by
      have bWire : scale (-192*a) B=scale (12*a) (scale (-16:R) B) := by
        simp only [scale]
        congr 1 <;> ring
      rw [bWire,←first]
    _=(16*a)*Segre.det (scale a p) E C := by simp only [Segre.det,add,scale]; ring
    _=_ := by rw [first]; simp only [Segre.det,scale]; ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Euler
