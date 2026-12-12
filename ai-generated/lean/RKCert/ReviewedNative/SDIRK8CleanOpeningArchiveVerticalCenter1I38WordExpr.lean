module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ProjectionExpr
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveHistoricalOrdinaryRows
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ProjectionExpr

@[expose] public section

/-! The executable three-slot words use the backward factorial
read, proven equal to the literal historical left fold. The
four opening/suffix marks, slot five, and strict final hop keep
their original indexing and order. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open Polynomial SmallProjectiveCubicCut IntegralWord ArchiveQ0
open VerticalCenter2Suffix (ordinaryPair firstMark secondMark omitThree)

variable {m : ℕ} {R : Type*} [CommRing R]

def i38PairRead (env : Fin m→R) (p : Pair (I38Expr m)) : Pair R :=
  ⟨i38ExprRead env p.x,i38ExprRead env p.z⟩

def i38TerminalExpr (g : I38Expr m) :
    List (Option (Pair (I38Expr m)))→(ℕ→I38Expr m)→ℕ→I38Expr m
  | [], f,j=>f j
  | none::w,f,j=>i38TerminalExpr g w f (j+1)-g*i38TerminalExpr g w f j
  | some p::w,f,j=>I38Expr.lit ((j+1:ℕ):ℤ)*p.z*i38TerminalExpr g w f (j+1)-
    p.x*i38TerminalExpr g w f j

theorem i38_terminal_expr_read (env : Fin m→R) (g : I38Expr m)
    (w : List (Option (Pair (I38Expr m)))) (f : ℕ→I38Expr m) (j : ℕ) :
    i38ExprRead env (i38TerminalExpr g w f j)=readTerminal (i38ExprRead env g)
      (w.map (Option.map (i38PairRead env))) (fun k=>i38ExprRead env (f k)) j := by
  induction w generalizing j with
  | nil=>rfl
  | cons p w ih =>
    cases p with
    | none =>
      simp only [i38TerminalExpr,readTerminal,List.map_cons,Option.map_none,
        i38_read_sub,i38_read_mul,ih]
    | some p =>
      simp only [i38TerminalExpr,readTerminal,List.map_cons,Option.map_some,i38PairRead,
        i38_read_sub,i38_read_mul,i38_read_lit,Int.cast_natCast,ih]

theorem i38_head_leg_read (env : Fin m→R) (g v : I38Expr m) (i : Fin 4) :
    i38ExprRead env (i38HeadLeg g v i)=rearHead (i38ExprRead env g) (i38ExprRead env v) i := by
  exact congrFun (congrFun (i38_W_legs_read env g v) true) i

def i38HeadMomentExpr (g v : I38Expr m) (j : ℕ) : I38Expr m :=
  i38Dot (i38HeadLeg g v) (fun i=>I38Expr.lit (mass (j+i.val+1):ℤ))

theorem i38_head_moment_expr_read (env : Fin m→R) (g v : I38Expr m) (j : ℕ) :
    i38ExprRead env (i38HeadMomentExpr g v j)=moment (rearHead (i38ExprRead env g)
      (i38ExprRead env v)) j := by
  simp only [i38HeadMomentExpr,i38_dot_read,i38_head_leg_read,
    i38_read_lit,Int.cast_natCast,moment,basisMoment]

private theorem historical_front_word_backwards (g : R) (w : List (Option (Pair R))) (f : ℕ→R) :
    historicalMomentEval f (historicalFrontWord g w)=readTerminal g w f 0 := by
  rw [historicalFrontWord,historical_fold_dual,historical_moment_eval_monomial,one_mul]

def i38Marks (p : Fin 6→Pair (I38Expr m)) (i : Fin 3) : List (Option (Pair (I38Expr m))) :=
  [some (p (firstMark i)),some (p (secondMark i)),some (p 3),some (p 4)]

def i38OrdinaryEExpr (g v : I38Expr m) (p : Fin 6→Pair (I38Expr m)) (i : Fin 3) : I38Expr m :=
  let x:=p (archiveOpeningIndex (omitThree i))
  g*x.z*i38TerminalExpr g (i38Marks p i++[some (p 5)]) (i38HeadMomentExpr g v) 0

def i38OrdinaryOExpr (g v : I38Expr m) (p : Fin 6→Pair (I38Expr m)) (i : Fin 3) : I38Expr m :=
  let x:=p (archiveOpeningIndex (omitThree i))
  (x.x*(p 5).z-x.z*(p 5).x)*i38TerminalExpr g (i38Marks p i++[none]) (i38HeadMomentExpr g v) 0

theorem i38_ordinary_E_expr_read (env : Fin m→R) (g v : I38Expr m)
    (p : Fin 6→Pair (I38Expr m)) (i : Fin 3) :
    i38ExprRead env (i38OrdinaryEExpr g v p i)=
      historicalOrdinaryE (i38ExprRead env g) (i38ExprRead env v)
        (fun j=>i38PairRead env (p j)) i := by
  simp only [i38OrdinaryEExpr,i38_read_mul,i38_terminal_expr_read,i38_head_moment_expr_read,
    historicalOrdinaryE,historical_front_word_backwards,ordinaryPair,i38PairRead,
    i38Marks,historicalOrdinaryMarks,List.map_append,List.map_cons,List.map_nil,Option.map_some]

theorem i38_ordinary_O_expr_read (env : Fin m→R) (g v : I38Expr m)
    (p : Fin 6→Pair (I38Expr m)) (i : Fin 3) :
    i38ExprRead env (i38OrdinaryOExpr g v p i)=
      historicalOrdinaryO (i38ExprRead env g) (i38ExprRead env v)
        (fun j=>i38PairRead env (p j)) i := by
  simp only [i38OrdinaryOExpr,i38_read_mul,i38_read_sub,i38_terminal_expr_read,i38_head_moment_expr_read,
    historicalOrdinaryO,historical_front_word_backwards,ordinaryPair,i38PairRead,
    i38Marks,historicalOrdinaryMarks,List.map_append,List.map_cons,List.map_nil,Option.map_some,
    Option.map_none]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
