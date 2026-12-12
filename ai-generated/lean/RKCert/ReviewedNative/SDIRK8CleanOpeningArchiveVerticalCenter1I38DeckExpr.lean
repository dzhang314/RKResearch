module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38WordExpr
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveHistoricalClockSlots
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Clock-pair expressions on an arbitrary four-slot input.
The middle two are the literal historical cross pairs, not
the guard-divided auxiliary middle; slot 5 is unchanged. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open SmallProjectiveCubicCut ArchiveQ0 ArchiveQ0.ExteriorPencil

variable {m : ℕ} {R : Type*} [CommRing R]

def i38HistoricalClockLeg (h : Fin 4→I38Expr m) : Fin 4→I38Expr m :=
  ![0,h 0,2*h 1,3*h 2]

def i38HistoricalFormsExpr (g x n d : I38Expr m) : Bool→Fin 4→I38Expr m
  | false => i38HopLeg g (i38HeadLeg g x)
  | true => fun i=>d*i38HistoricalClockLeg (i38HeadLeg g x) i-n*i38HeadLeg g x i

private theorem i38_historical_head_expr_read (env : Fin m→R) (g x : I38Expr m) (i : Fin 4) :
    i38ExprRead env (i38HeadLeg g x i)=historicalHead (i38ExprRead env g) (i38ExprRead env x) i :=
  i38_head_leg_read env g x i

private theorem i38_historical_clock_expr_read (env : Fin m→R) (g x : I38Expr m) (i : Fin 4) :
    i38ExprRead env (i38HistoricalClockLeg (i38HeadLeg g x) i)=
      historicalClock (historicalHead (i38ExprRead env g) (i38ExprRead env x)) i := by
  fin_cases i <;> simp [i38HistoricalClockLeg,historicalClock,i38_historical_head_expr_read,
    i38_read_ofNat env 0,i38_read_ofNat env 2,i38_read_ofNat env 3]

theorem i38_historical_forms_expr_read (env : Fin m→R) (g x n d : I38Expr m) :
    (fun b i=>i38ExprRead env (i38HistoricalFormsExpr g x n d b i))=
      historicalForms (i38ExprRead env g) (i38ExprRead env x) (i38ExprRead env n) (i38ExprRead env d) := by
  funext b i
  cases b
  · exact congrFun (congrFun (i38_W_legs_read env g x) false) i
  · simp only [i38HistoricalFormsExpr,i38_read_mul,i38_read_sub,i38_historical_clock_expr_read,
      i38_historical_head_expr_read,historicalForms]

def i38HistoricalTableExpr (g u v : I38Expr m) (q : Fin 4→I38Expr m)
    (kind : MomentSlot) (i j : Bool) : I38Expr m :=
  i38MomentTable g kind (i38HistoricalFormsExpr g u (q 1) (q 0))
    (i38HistoricalFormsExpr g v (q 2) (q 0)) i j

theorem i38_historical_table_expr_read (env : Fin m→R) (g u v : I38Expr m)
    (q : Fin 4→I38Expr m) (kind : MomentSlot) (i j : Bool) :
    i38ExprRead env (i38HistoricalTableExpr g u v q kind i j)=
      historicalTable (i38ExprRead env g) (i38ExprRead env u) (i38ExprRead env v) kind
        ⟨i38ExprRead env (q 1),i38ExprRead env (q 0)⟩
        ⟨i38ExprRead env (q 2),i38ExprRead env (q 0)⟩ i j := by
  simp only [i38HistoricalTableExpr,i38_moment_table_read,i38_historical_forms_expr_read,
    historicalTable,historical_kernel_word]
  rfl

def i38HistoricalMiddleExpr (g u v : I38Expr m) (q : Fin 4→I38Expr m) (front : Bool) :
    Pair (I38Expr m) :=
  let B:=i38HistoricalTableExpr g u v q .mass
  let K:=i38HistoricalTableExpr g u v q .clock
  let T:=i38HistoricalTableExpr g u v q .strict
  if front then
    ⟨T false false*K true false-T true false*K false false,
      T false false*B true false-T true false*B false false⟩
  else
    ⟨T false false*K false true-T false true*K false false,
      T false false*B false true-T false true*B false false⟩

theorem i38_historical_middle_expr_read (env : Fin m→R) (g u v : I38Expr m)
    (q : Fin 4→I38Expr m) (front : Bool) :
    i38PairRead env (i38HistoricalMiddleExpr g u v q front)=
      historicalMiddlePair (i38ExprRead env g) (i38ExprRead env u) (i38ExprRead env v)
        (fun j=>i38ExprRead env (q j)) front := by
  cases front <;> simp only [i38PairRead,i38HistoricalMiddleExpr,historicalMiddlePair,
    Bool.false_eq_true,ite_true,ite_false,i38_read_mul,i38_read_sub,i38_historical_table_expr_read]

def i38HistoricalSixPairsExpr (g u v : I38Expr m) (q : Fin 4→I38Expr m) :
    Fin 6→Pair (I38Expr m) :=
  ![⟨g*(1+u),1⟩,⟨g*(1+2*u),1⟩,⟨q 1,q 0⟩,i38HistoricalMiddleExpr g u v q true,
    i38HistoricalMiddleExpr g u v q false,⟨q 0-q 2,q 0⟩]

theorem i38_historical_six_pairs_expr_read (env : Fin m→R) (g u v : I38Expr m)
    (q : Fin 4→I38Expr m) :
    (fun j=>i38PairRead env (i38HistoricalSixPairsExpr g u v q j))=
      historicalSixPairs (i38ExprRead env g) (i38ExprRead env u) (i38ExprRead env v)
        (fun j=>i38ExprRead env (q j)) := by
  funext j
  fin_cases j
  · simp [i38HistoricalSixPairsExpr,historicalSixPairs,i38PairRead,i38_read_ofNat env 1]
  · simp [i38HistoricalSixPairsExpr,historicalSixPairs,i38PairRead,
      i38_read_ofNat env 1,i38_read_ofNat env 2]
  · rfl
  · exact i38_historical_middle_expr_read env g u v q true
  · exact i38_historical_middle_expr_read env g u v q false
  · rfl

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
