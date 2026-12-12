module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38StrictFFWindow
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38StrictFTWindow
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38StrictTFWindow
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38StrictTTWindow
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38NormalizedBank

@[expose] public section

/-! The four paid strict W/W table windows determine the actual
normalized column 3.a through degree two. Only that signed
two-by-two determinant is taken. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open Polynomial SmallProjectiveCubicCut GradedPathHeight.MiddlePencil
open ArchiveQ0.ExteriorPencil.NormalizedColumns
open VerticalCenter1Model (centerOneCubic)

variable {R : Type*} [CommRing R]

def i38StrictWWStageTable : Bool→Bool→A01Window
  | false,false=>i38StrictFFWindow
  | false,true=>i38StrictFTWindow
  | true,false=>i38StrictTFWindow
  | true,true=>i38StrictTTWindow

def i38StrictWWStageA : A01Window := i38WindowDetTwo i38StrictWWStageTable

theorem i38_strict_WW_three_table_fits (a u w : R) (inverse : w*(1470:R)=1)
    (clean : u^2=1+2*u) (cubic : centerOneCubic u a=0) (i j : Bool) :
    let G:=centerOneI38FiveDiagonal a u w
    let d:=centerOneI38ScaleRead a u w
    A01WindowFits a u w 3 (i38StrictWWStageTable i j)
      (a01PairTable G (historicalWord .strict) (i38StockLeg G (C u) true)
        (i38StockLeg G (1+C (d^2)*X) true) i j) := by
  cases i <;> cases j
  · exact i38_strict_ff_three_window_fits a u w inverse clean cubic
  · exact i38_strict_ft_three_window_fits a u w inverse clean cubic
  · exact i38_strict_tf_three_window_fits a u w inverse clean cubic
  · exact i38_strict_tt_three_window_fits a u w inverse clean cubic

theorem i38_strict_WW_three_column_a_fits (a u w : R) (inverse : w*(1470:R)=1)
    (clean : u^2=1+2*u) (cubic : centerOneCubic u a=0) :
    let G:=centerOneI38FiveDiagonal a u w
    let d:=centerOneI38ScaleRead a u w
    A01WindowFits a u w 3 i38StrictWWStageA ((normalized G (C u) (1+C (d^2)*X) 3).a) := by
  let G:=centerOneI38FiveDiagonal a u w
  let d:=centerOneI38ScaleRead a u w
  let V:=1+C (d^2)*X
  let T:=a01PairTable G (historicalWord .strict) (i38StockLeg G (C u) true)
    (i38StockLeg G V true)
  have h:=i38_window_det_two_fits a u w inverse clean cubic 3 i38StrictWWStageTable T
    (i38_strict_WW_three_table_fits a u w inverse clean cubic)
  have z:=congrArg Segre.Col.a (i38_normalized_stock_pair_projection G (C u) V (3:Fin 4))
  change (normalized G (C u) V 3).a=((1 : ℤ) : R[X])*detTwo T at z
  rw [Int.cast_one,one_mul] at z
  change A01WindowFits a u w 3 i38StrictWWStageA ((normalized G (C u) V 3).a)
  rw [z]
  exact h

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
