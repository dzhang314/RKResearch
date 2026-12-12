module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ProjectionExpr
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveRawReducedPhysical
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! The signs 16, −4, −4, 1 arise from the two J views and
the normalized column signs. The four original cofactors
use exactly their stock deletion signs. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open SmallProjectiveCubicCut ArchiveQ0.ExteriorPencil ArchiveQ0.ExteriorPencil.NormalizedColumns
open _root_.RKResearch.Certified.PolynomialRankOneConstantColumns (scale)
open _root_.RKResearch.Certified.PolynomialFourColumnGuard (cofactors)

variable {m : ℕ} {R : Type*} [CommRing R]

def i38ColumnScale (t : I38Expr m) (p : Segre.Col (I38Expr m)) : Segre.Col (I38Expr m) :=
  ⟨t*p.a,t*p.b,t*p.c⟩

private theorem i38_column_scale_read (env : Fin m→R) (t : I38Expr m)
    (p : Segre.Col (I38Expr m)) :
    i38ColumnRead env (i38ColumnScale t p)=scale (i38ExprRead env t) (i38ColumnRead env p) := by
  simp only [i38ColumnRead,i38ColumnScale,i38_read_mul,scale]

def i38NormalizedExpr (g u v : I38Expr m) : Fin 4→Segre.Col (I38Expr m) :=
  ![i38ColumnScale 16 (i38Projection g (i38JLegs g u) (i38JLegs g v)),
    i38ColumnScale (-4) (i38Projection g (i38WLegs g u) (i38JLegs g v)),
    i38ColumnScale (-4) (i38Projection g (i38JLegs g u) (i38WLegs g v)),
    i38Projection g (i38WLegs g u) (i38WLegs g v)]

theorem i38_normalized_expr_read (env : Fin m→R) (g u v : I38Expr m) (i : Fin 4) :
    i38ColumnRead env (i38NormalizedExpr g u v i)=
      normalized (i38ExprRead env g) (i38ExprRead env u) (i38ExprRead env v) i := by
  fin_cases i <;>
    simp [i38NormalizedExpr,normalized,i38_column_scale_read,i38_projection_read,i38_J_legs_read,
      i38_W_legs_read,a01_pair_projection,a01PairVectors,J,W,Y_scale_left,Y_scale_right,scale,
      i38_read_ofNat env 4,i38_read_ofNat env 16]
  all_goals refine ⟨?_,?_,?_⟩ <;> ring

def i38DetExpr (x y z : Segre.Col (I38Expr m)) : I38Expr m :=
  x.a*(y.b*z.c-y.c*z.b)-y.a*(x.b*z.c-x.c*z.b)+z.a*(x.b*y.c-x.c*y.b)

theorem i38_det_expr_read (env : Fin m→R) (x y z : Segre.Col (I38Expr m)) :
    i38ExprRead env (i38DetExpr x y z)=
      Segre.det (i38ColumnRead env x) (i38ColumnRead env y) (i38ColumnRead env z) := by
  simp only [i38DetExpr,i38ColumnRead,Segre.det,i38_read_add,i38_read_sub,i38_read_mul]

/-- This bank may receive independently checked input columns,
so arithmetic need not re-evaluate the three projections in
each separate cofactor. -/
def i38CofactorExpr (c : Fin 4→Segre.Col (I38Expr m)) : Fin 4→I38Expr m :=
  ![i38DetExpr (c 1) (c 2) (c 3),-i38DetExpr (c 0) (c 2) (c 3),
    i38DetExpr (c 0) (c 1) (c 3),-i38DetExpr (c 0) (c 1) (c 2)]

theorem i38_cofactor_expr_read (env : Fin m→R) (c : Fin 4→Segre.Col (I38Expr m)) (i : Fin 4) :
    i38ExprRead env (i38CofactorExpr c i)=cofactors (fun k=>i38ColumnRead env (c k)) i := by
  fin_cases i <;> simp [i38CofactorExpr,cofactors,i38_det_expr_read]

theorem i38_raw_normalized_expr_read (env : Fin m→R) (g u v : I38Expr m) (i : Fin 4) :
    i38ExprRead env (i38CofactorExpr (i38NormalizedExpr g u v) i)=
      archiveRawNormalizedR (i38ExprRead env g) (i38ExprRead env u) (i38ExprRead env v) i := by
  rw [i38_cofactor_expr_read]
  simp only [archiveRawNormalizedR,i38_normalized_expr_read]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
