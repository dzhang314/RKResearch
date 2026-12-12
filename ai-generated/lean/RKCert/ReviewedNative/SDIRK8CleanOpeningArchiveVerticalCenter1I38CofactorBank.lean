module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38PolarWindow
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38NormalizedExpr
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Transfer the three coordinates of any fitted column bank
through the literal signed 3×3 cofactors. This may be used with
clipped widths and does not evaluate the source column windows. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open Polynomial SmallProjectiveCubicCut GradedPathHeight.MiddlePencil
open ArchiveQ0.ExteriorPencil.NormalizedColumns
open _root_.RKResearch.Certified.PolynomialFourColumnGuard (cofactors)
open VerticalCenter1Model (centerOneCubic)

variable {R : Type*} [CommRing R]

def i38WindowDetThree (p q r : Segre.Col A01Window) : A01Window :=
  let x:=a01WindowMul p.a (a01WindowSub (a01WindowMul q.b r.c) (a01WindowMul q.c r.b))
  let y:=a01WindowMul q.a (a01WindowSub (a01WindowMul p.b r.c) (a01WindowMul p.c r.b))
  let z:=a01WindowMul r.a (a01WindowSub (a01WindowMul p.b q.c) (a01WindowMul p.c q.b))
  a01WindowAdd (a01WindowSub x y) z

theorem i38_window_det_three_fits (a u w : R) (inverse : w*(1470:R)=1)
    (clean : u^2=1+2*u) (cubic : centerOneCubic u a=0) (n : ℕ)
    (p q r : Segre.Col A01Window) (P Q V : Segre.Col R[X])
    (fp : I38ColumnFits a u w n p P) (fq : I38ColumnFits a u w n q Q)
    (fr : I38ColumnFits a u w n r V) :
    A01WindowFits a u w n (i38WindowDetThree p q r) (Segre.det P Q V) := by
  apply a01_window_add_fits a u w inverse clean cubic
  · apply a01_window_sub_fits a u w inverse clean cubic
    · apply a01_window_mul_fits a u w inverse clean cubic fp.1
      apply a01_window_sub_fits a u w inverse clean cubic
      · exact a01_window_mul_fits a u w inverse clean cubic fq.2.1 fr.2.2
      · exact a01_window_mul_fits a u w inverse clean cubic fq.2.2 fr.2.1
    · apply a01_window_mul_fits a u w inverse clean cubic fq.1
      apply a01_window_sub_fits a u w inverse clean cubic
      · exact a01_window_mul_fits a u w inverse clean cubic fp.2.1 fr.2.2
      · exact a01_window_mul_fits a u w inverse clean cubic fp.2.2 fr.2.1
  · apply a01_window_mul_fits a u w inverse clean cubic fr.1
    apply a01_window_sub_fits a u w inverse clean cubic
    · exact a01_window_mul_fits a u w inverse clean cubic fp.2.1 fq.2.2
    · exact a01_window_mul_fits a u w inverse clean cubic fp.2.2 fq.2.1

def i38SignedCofactorBank (C : Fin 4→Segre.Col A01Window) : Fin 4→A01Window :=
  let d (i j k : Fin 4):=i38WindowDetThree (C i) (C j) (C k)
  let Z:=a01WindowC (a01ScaledCast 0)
  ![d 1 2 3,a01WindowSub Z (d 0 2 3),d 0 1 3,a01WindowSub Z (d 0 1 2)]

theorem i38_signed_cofactor_bank_fits (a u w : R) (inverse : w*(1470:R)=1)
    (clean : u^2=1+2*u) (cubic : centerOneCubic u a=0) (n : ℕ)
    (C : Fin 4→Segre.Col A01Window) (G U V : R[X])
    (fit : ∀i,I38ColumnFits a u w n (C i) (normalized G U V i)) (i : Fin 4) :
    A01WindowFits a u w n (i38SignedCofactorBank C i) (archiveRawNormalizedR G U V i) := by
  let T:=normalized G U V
  let Z:=a01WindowC (a01ScaledCast 0)
  have d (x y z : Fin 4) :
      A01WindowFits a u w n (i38WindowDetThree (C x) (C y) (C z))
        (Segre.det (T x) (T y) (T z)) :=
    i38_window_det_three_fits a u w inverse clean cubic n _ _ _ _ _ _
      (fit x) (fit y) (fit z)
  have zero : A01WindowFits a u w n Z (0:R[X]) := by
    simpa only [Z,a01_unit_read_cast,Int.cast_zero,C_0] using
      a01_window_const_fits a u w n (a01ScaledCast 0)
  fin_cases i
  · exact d 1 2 3
  · have h:=a01_window_sub_fits a u w inverse clean cubic zero (d 0 2 3)
    rw [zero_sub] at h
    exact h
  · exact d 0 1 3
  · have h:=a01_window_sub_fits a u w inverse clean cubic zero (d 0 1 2)
    rw [zero_sub] at h
    exact h

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
