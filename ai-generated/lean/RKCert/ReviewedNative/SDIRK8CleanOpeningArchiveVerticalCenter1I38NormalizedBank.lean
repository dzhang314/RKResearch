module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38PolarWindow
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38MomentBankWindow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! A fitted common moment provider gives all four actual
normalized columns; the same theorem accepts shallow staged
literal table checkpoints without repeating the moment evaluator. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open Polynomial SmallProjectiveCubicCut GradedPathHeight.MiddlePencil
open ArchiveQ0.ExteriorPencil ArchiveQ0.ExteriorPencil.NormalizedColumns
open VerticalCenter1Model (centerOneCubic)
open _root_.RKResearch.Certified.PolynomialRankOneConstantColumns (scale)

variable {R : Type*} [CommRing R]

def i38NormalizedFlags : Fin 4→Bool×Bool×ℤ :=
  ![(false,false,16),(true,false,-4),(false,true,-4),(true,true,1)]

theorem i38_normalized_stock_pair_projection (g u v : R) (i : Fin 4) :
    normalized g u v i=
      scale ((i38NormalizedFlags i).2.2:R)
        (a01PairProjection g (i38StockLeg g u (i38NormalizedFlags i).1)
          (i38StockLeg g v (i38NormalizedFlags i).2.1)) := by
  fin_cases i <;> simp [i38NormalizedFlags,i38StockLeg,normalized,a01_pair_projection,
    a01PairVectors,J,W,Y_scale_left,Y_scale_right,scale]
  all_goals refine ⟨?_,?_,?_⟩ <;> ring

def i38WindowScaleCol (c : ℤ) (p : Segre.Col A01Window) : Segre.Col A01Window :=
  let d:=a01WindowC (a01ScaledCast c)
  ⟨a01WindowMul d p.a,a01WindowMul d p.b,a01WindowMul d p.c⟩

theorem i38_window_scale_col_fits (a u w : R) (inverse : w*(1470:R)=1)
    (clean : u^2=1+2*u) (cubic : centerOneCubic u a=0) (n : ℕ)
    (c : ℤ) (p : Segre.Col A01Window) (P : Segre.Col R[X])
    (fit : I38ColumnFits a u w n p P) :
    I38ColumnFits a u w n (i38WindowScaleCol c p) (scale (c:R[X]) P) := by
  have d:=a01_window_const_fits a u w n (a01ScaledCast c)
  rw [a01_unit_read_cast,map_intCast] at d
  exact ⟨a01_window_mul_fits a u w inverse clean cubic d fit.1,
    a01_window_mul_fits a u w inverse clean cubic d fit.2.1,
    a01_window_mul_fits a u w inverse clean cubic d fit.2.2⟩

def i38NormalizedBankWindows (T : Bool→Bool→MomentSlot→Bool→Bool→A01Window)
    (i : Fin 4) : Segre.Col A01Window :=
  let c:=i38NormalizedFlags i
  let t:=T c.1 c.2.1
  i38WindowScaleCol c.2.2 (i38WindowTriple (t .mass) (t .strict) (t .clock))

theorem i38_normalized_bank_windows_fits (a u w : R) (inverse : w*(1470:R)=1)
    (clean : u^2=1+2*u) (cubic : centerOneCubic u a=0)
    (G U V : R[X]) (width : ℕ)
    (T : Bool→Bool→MomentSlot→Bool→Bool→A01Window)
    (fit : ∀ wf wr kind j k,A01WindowFits a u w width (T wf wr kind j k)
      (a01PairTable G (historicalWord kind) (i38StockLeg G U wf) (i38StockLeg G V wr) j k))
    (i : Fin 4) :
    I38ColumnFits a u w width (i38NormalizedBankWindows T i) (normalized G U V i) := by
  let c:=i38NormalizedFlags i
  let t:=T c.1 c.2.1
  let M (kind : MomentSlot):=a01PairTable G (historicalWord kind)
    (i38StockLeg G U c.1) (i38StockLeg G V c.2.1)
  have h : I38ColumnFits a u w width (i38WindowTriple (t .mass) (t .strict) (t .clock))
      (a01PairProjection G (i38StockLeg G U c.1) (i38StockLeg G V c.2.1)) :=
    i38_window_triple_fits a u w inverse clean cubic width (t .mass) (t .strict) (t .clock)
      (M .mass) (M .strict) (M .clock) (fit c.1 c.2.1 .mass) (fit c.1 c.2.1 .strict)
      (fit c.1 c.2.1 .clock)
  rw [i38_normalized_stock_pair_projection]
  exact i38_window_scale_col_fits a u w inverse clean cubic width c.2.2 _ _ h

def i38SharedMomentProvider (Gpow : Fin 8→A01Window) (Spow : Fin 4→A01Scaled)
    (wf wr : Bool) (kind : MomentSlot) (j k : Bool) : A01Window :=
  i38MomentBankWindow Gpow Spow kind wf wr j k

theorem i38_normalized_shared_windows_fits (a u w : R) (inverse : w*(1470:R)=1)
    (clean : u^2=1+2*u) (cubic : centerOneCubic u a=0)
    (G : R[X]) (s : R) (Gpow : Fin 8→A01Window) (Spow : Fin 4→A01Scaled) (width : ℕ)
    (gfit : ∀k,A01WindowFits a u w width (Gpow k) (G^k.val))
    (sfit : ∀r,a01UnitRead a u w (Spow r)=s^r.val) (i : Fin 4) :
    I38ColumnFits a u w width (i38NormalizedBankWindows (i38SharedMomentProvider Gpow Spow) i)
      (normalized G (C u) (1+C s*X) i) := by
  apply i38_normalized_bank_windows_fits a u w inverse clean cubic
  intro wf wr kind j k
  exact i38_moment_bank_window_fits a u w inverse clean cubic G s Gpow Spow width
    gfit sfit kind wf wr j k

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
