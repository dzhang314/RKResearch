module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38NormalizedExpr
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38FivePathInputs

@[expose] public section

/-! A five-slot read of the original signed cofactors on the exact
fitted path. The integer-check interface compares arbitrary
encodings after scale alignment; no proof relies on a particular
normal form of denominator exponents. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open Polynomial
open VerticalCenter1Model (centerOneCubic)

def i38FiveCofactorExpr (i : Fin 4) : I38Expr 3 :=
  i38CofactorExpr (i38NormalizedExpr (.input 0) (.input 1) (.input 2)) i

def i38FiveCofactorWindow (i : Fin 4) : A01Window :=
  i38ExprWindow i38FivePathWindow (i38FiveCofactorExpr i)

def A01SameAtCommonScale (p q : A01Scaled) : Prop :=
  let n:=max p.exponent q.exponent
  a01ScaleUp n p=a01ScaleUp n q

variable {R : Type*} [CommRing R]

theorem a01_same_at_common_scale_read (a u w : R) (inverse : w*(1470:R)=1)
    (clean : u^2=1+2*u) (cubic : centerOneCubic u a=0) (p q : A01Scaled)
    (same : A01SameAtCommonScale p q) :
    a01UnitRead a u w p=a01UnitRead a u w q := by
  let n:=max p.exponent q.exponent
  have h : a01ScaleUp n p=a01ScaleUp n q := same
  have e:=congrArg (a01SixRead ((1470:R)*a) u) h
  rw [a01_scale_up_read a u clean cubic (a01_fits_unit_read a u w inverse p) (le_max_left _ _),
    a01_scale_up_read a u clean cubic (a01_fits_unit_read a u w inverse q) (le_max_right _ _)] at e
  have t:=congrArg (fun s : R=>w^n*s) e
  simpa only [n,←mul_assoc,←mul_pow,inverse,one_pow,one_mul] using t

theorem i38_five_cofactor_window_fits (a u w : R) (inverse : w*(1470:R)=1)
    (clean : u^2=1+2*u) (cubic : centerOneCubic u a=0) (i : Fin 4) :
    A01WindowFits a u w 5 (i38FiveCofactorWindow i)
      (archiveRawNormalizedR (centerOneI38FiveDiagonal a u w) (C u)
        (C (1:R)+C ((centerOneI38ScaleRead a u w)^2)*X) i) := by
  have e:=i38_expr_window_fits a u w inverse clean cubic 5 i38FivePathWindow
    (i38FiveActualPath a u w) (i38_five_path_window_fits a u w inverse clean cubic)
    (i38FiveCofactorExpr i)
  change A01WindowFits a u w 5 (i38FiveCofactorWindow i)
    (i38ExprRead (i38FiveActualPath a u w)
      (i38CofactorExpr (i38NormalizedExpr (.input 0) (.input 1) (.input 2)) i)) at e
  rw [i38_raw_normalized_expr_read,i38_read_input,i38_read_input,i38_read_input] at e
  exact e

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
