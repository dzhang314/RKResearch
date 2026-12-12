module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38DeckExpr
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38FivePathInputs
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38FiveCandidate
import Mathlib.Tactic.FinCases

@[expose] public section

/-! The three-slot literal E and O windows read from five
fitted slots of the raw four-cofactor path. The shift is exactly
divX twice, not a cancellation of a cofactor or a guard. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open Polynomial
open VerticalCenter1Model (centerOneCubic)
open VerticalCenter1Sparse
  (centerOneRawReducedQ centerOneCandidateStripE centerOneCandidateStripO)

variable {R : Type*} [CommRing R]

noncomputable def i38WordRawQ (a u w : R) (k : Fin 4) : R[X] :=
  centerOneRawReducedQ (i38FiveActualPath a u w 0)
    (i38FiveActualPath a u w 1) (i38FiveActualPath a u w 2) k

noncomputable def i38WordActualInputs (a u w : R) : Fin 7→R[X] :=
  let A:=i38FiveActualPath a u w
  let T (k : Fin 4):=(i38WordRawQ a u w k).divX.divX
  ![A 0,A 1,A 2,T 0,T 1,T 2,T 3]

def i38WordInputs (Q : Fin 4→A01Window) : Fin 7→A01Window :=
  ![i38FivePathWindow 0,i38FivePathWindow 1,i38FivePathWindow 2,
    a01WindowDivTwo (Q 0),a01WindowDivTwo (Q 1),
    a01WindowDivTwo (Q 2),a01WindowDivTwo (Q 3)]

private theorem i38_word_input_fits (a u w : R) (inverse : w*(1470:R)=1)
    (clean : u^2=1+2*u) (cubic : centerOneCubic u a=0) (Q : Fin 4→A01Window)
    (fit : ∀k,A01WindowFits a u w 5 (Q k) (i38WordRawQ a u w k)) (i : Fin 7) :
    A01WindowFits a u w 3 (i38WordInputs Q i) (i38WordActualInputs a u w i) := by
  fin_cases i
  · exact a01_window_narrow a u w (by decide : 3≤5)
      (i38_five_path_window_fits a u w inverse clean cubic 0)
  · exact a01_window_narrow a u w (by decide : 3≤5)
      (i38_five_path_window_fits a u w inverse clean cubic 1)
  · exact a01_window_narrow a u w (by decide : 3≤5)
      (i38_five_path_window_fits a u w inverse clean cubic 2)
  · exact a01_window_div_two_fits a u w (fit 0)
  · exact a01_window_div_two_fits a u w (fit 1)
  · exact a01_window_div_two_fits a u w (fit 2)
  · exact a01_window_div_two_fits a u w (fit 3)

def i38WordQExpr : Fin 4→I38Expr 7 :=
  ![.input 3,.input 4,.input 5,.input 6]

def i38StripWordExpr (even : Bool) (i : Fin 3) : I38Expr 7 :=
  let p:=i38HistoricalSixPairsExpr (.input 0) (.input 1) (.input 2) i38WordQExpr
  if even then i38OrdinaryEExpr (.input 0) (.input 2) p i
  else i38OrdinaryOExpr (.input 0) (.input 2) p i

def i38StripWordWindow (Q : Fin 4→A01Window) (even : Bool) (i : Fin 3) : A01Window :=
  i38ExprWindow (i38WordInputs Q) (i38StripWordExpr even i)

private theorem i38_word_q_read (a u w : R) :
    (fun k=>i38ExprRead (i38WordActualInputs a u w) (i38WordQExpr k))=
      fun k=>(i38WordRawQ a u w k).divX.divX := by
  funext k
  fin_cases k <;> rfl

private theorem i38_strip_word_expr_read (a u w : R) (even : Bool) (i : Fin 3) :
    let G:=centerOneI38FiveDiagonal a u w
    let d:=centerOneI38ScaleRead a u w
    i38ExprRead (i38WordActualInputs a u w) (i38StripWordExpr even i)=
      if even then centerOneCandidateStripE u d G i else centerOneCandidateStripO u d G i := by
  cases even <;> simp only [i38StripWordExpr,Bool.false_eq_true,ite_true,ite_false,
    i38_ordinary_E_expr_read,i38_ordinary_O_expr_read,i38_historical_six_pairs_expr_read,
    i38_read_input,i38_word_q_read] <;> rfl

theorem i38_strip_word_window_fits (a u w : R) (inverse : w*(1470:R)=1)
    (clean : u^2=1+2*u) (cubic : centerOneCubic u a=0) (Q : Fin 4→A01Window)
    (fit : ∀k,A01WindowFits a u w 5 (Q k) (i38WordRawQ a u w k))
    (even : Bool) (i : Fin 3) :
    let G:=centerOneI38FiveDiagonal a u w
    let d:=centerOneI38ScaleRead a u w
    A01WindowFits a u w 3 (i38StripWordWindow Q even i)
      (if even then centerOneCandidateStripE u d G i else centerOneCandidateStripO u d G i) := by
  have h:=i38_expr_window_fits a u w inverse clean cubic 3 (i38WordInputs Q)
    (i38WordActualInputs a u w) (i38_word_input_fits a u w inverse clean cubic Q fit)
    (i38StripWordExpr even i)
  rw [i38_strip_word_expr_read a u w even i] at h
  exact h

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
