module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ProjectionExpr
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1A01Window

@[expose] public section

/-! A width-polymorphic transfer for the literal determinant
and the two signed 2×2 polars. The tables can be supplied from
any previously fitted checkpoints. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open Polynomial SmallProjectiveCubicCut GradedPathHeight.MiddlePencil
open VerticalCenter1Model (centerOneCubic)

variable {R : Type*} [CommRing R]

def i38WindowDetTwo (T : Bool→Bool→A01Window) : A01Window :=
  a01WindowSub (a01WindowMul (T false false) (T true true))
    (a01WindowMul (T false true) (T true false))

def i38WindowPolar (B T : Bool→Bool→A01Window) : A01Window :=
  a01WindowSub
    (a01WindowSub
      (a01WindowAdd (a01WindowMul (B false false) (T true true))
        (a01WindowMul (T false false) (B true true)))
      (a01WindowMul (B false true) (T true false)))
    (a01WindowMul (T false true) (B true false))

def i38WindowTriple (B T K : Bool→Bool→A01Window) : Segre.Col A01Window :=
  ⟨i38WindowDetTwo T,i38WindowPolar B T,i38WindowPolar K T⟩

def I38ColumnFits (a u w : R) (n : ℕ) (p : Segre.Col A01Window) (P : Segre.Col R[X]) : Prop :=
  A01WindowFits a u w n p.a P.a ∧ A01WindowFits a u w n p.b P.b ∧ A01WindowFits a u w n p.c P.c

theorem i38_window_det_two_fits (a u w : R) (inverse : w*(1470:R)=1)
    (clean : u^2=1+2*u) (cubic : centerOneCubic u a=0) (n : ℕ)
    (T : Bool→Bool→A01Window) (t : Bool→Bool→R[X])
    (fit : ∀ i j,A01WindowFits a u w n (T i j) (t i j)) :
    A01WindowFits a u w n (i38WindowDetTwo T) (detTwo t) := by
  apply a01_window_sub_fits a u w inverse clean cubic
  · exact a01_window_mul_fits a u w inverse clean cubic (fit false false) (fit true true)
  · exact a01_window_mul_fits a u w inverse clean cubic (fit false true) (fit true false)

theorem i38_window_polar_fits (a u w : R) (inverse : w*(1470:R)=1)
    (clean : u^2=1+2*u) (cubic : centerOneCubic u a=0) (n : ℕ)
    (B T : Bool→Bool→A01Window) (b t : Bool→Bool→R[X])
    (fB : ∀ i j,A01WindowFits a u w n (B i j) (b i j))
    (fT : ∀ i j,A01WindowFits a u w n (T i j) (t i j)) :
    A01WindowFits a u w n (i38WindowPolar B T) (polar b t) := by
  apply a01_window_sub_fits a u w inverse clean cubic
  · apply a01_window_sub_fits a u w inverse clean cubic
    · apply a01_window_add_fits a u w inverse clean cubic
      · exact a01_window_mul_fits a u w inverse clean cubic (fB false false) (fT true true)
      · exact a01_window_mul_fits a u w inverse clean cubic (fT false false) (fB true true)
    · exact a01_window_mul_fits a u w inverse clean cubic (fB false true) (fT true false)
  · exact a01_window_mul_fits a u w inverse clean cubic (fT false true) (fB true false)

theorem i38_window_triple_fits (a u w : R) (inverse : w*(1470:R)=1)
    (clean : u^2=1+2*u) (cubic : centerOneCubic u a=0) (n : ℕ)
    (B T K : Bool→Bool→A01Window) (b t k : Bool→Bool→R[X])
    (fB : ∀ i j,A01WindowFits a u w n (B i j) (b i j))
    (fT : ∀ i j,A01WindowFits a u w n (T i j) (t i j))
    (fK : ∀ i j,A01WindowFits a u w n (K i j) (k i j)) :
    I38ColumnFits a u w n (i38WindowTriple B T K) (a01Triple b t k) := by
  exact ⟨i38_window_det_two_fits a u w inverse clean cubic n T t fT,
    i38_window_polar_fits a u w inverse clean cubic n B T b t fB fT,
    i38_window_polar_fits a u w inverse clean cubic n K T k t fK fT⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
