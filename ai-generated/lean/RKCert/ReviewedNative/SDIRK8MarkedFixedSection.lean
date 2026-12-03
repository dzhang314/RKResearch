module

public import RKCert.ReviewedNative.SDIRK8MarkedPolynomialProjection
public import RKCert.ReviewedNative.SDIRK8LostCombinationRows
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FinCases

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.MarkedProjection
open Polynomial MarkedCell LostHead CenteredRead IntegerPolyRootReplay IntegerPolyRootReplay.Packing

def fix4 (j : ℤ) (u : ℕ→ZP) := add (u 0) (scale j (add (u 1) (scale j (add (u 2) (scale j (u 3))))))
def fix10 (j : ℤ) (u : ℕ→ZP) := add (u 0) (scale j (add (u 1) (scale j (add (u 2) (scale j (add (u 3) (scale j (add (u 4) (scale j (add (u 5) (scale j (add (u 6) (scale j (add (u 7) (scale j (add (u 8) (scale j (u 9))))))))))))))))))

variable {K : Type*} [Field K]

theorem reads4 (a : ℤ) (u : ℕ→ZP) (g : K) : IntegerPolyRootReplay.eval (fix4 a u) g=hor4 (a:K) (values g u) := by
  simp only [fix4,hor4,values,IntegerPolyRootReplay.eval_add,eval_scale]

theorem reads10 (a : ℤ) (u : ℕ→ZP) (g : K) : IntegerPolyRootReplay.eval (fix10 a u) g=hor10 (a:K) (values g u) := by
  simp only [fix10,hor10,values,IntegerPolyRootReplay.eval_add,eval_scale]

def srow (s : Cell) (a : ℤ) (i : ℕ) := fix4 a (s i)
def svalue (s : Cell) (a b : ℤ) := fix4 b (srow s a)

theorem local_4 (s : Cell) (g y : K) (a : ℤ) :
    hor4 y (values g (srow s a))=value s g (a:K) y := by
  simp only [hor4,values,srow,reads4,value,panel]

theorem local_both (s : Cell) (g : K) (a b : ℤ) :
    IntegerPolyRootReplay.eval (svalue s a b) g=value s g (a:K) (b:K) :=
  (reads4 _ _ _).trans (local_4 s g (b:K) a)

def lin (a : ℤ) := srow dataNNN a

theorem first_panel (g y : K) (a : ℤ) : (first g (a:K)).eval y=hor4 y (values g (lin a)) :=
  (first_read g (a:K) y).trans (local_4 dataNNN g y a).symm

theorem third_coeff [CharZero K] (g : K) (a : ℤ) : (first g (a:K)).coeff 3=IntegerPolyRootReplay.eval (lin a 3) g := by
  let : Infinite K:=Infinite.of_injective (fun n : ℕ=>(n:K)) Nat.cast_injective
  have he : first g (a:K)=hor4 X (fun i=>C (IntegerPolyRootReplay.eval (lin a i) g)):=by
    apply Polynomial.funext
    intro z
    rw [first_panel]
    simp only [hor4,values,Polynomial.eval_add,Polynomial.eval_mul,eval_X,eval_C]
  rw [he]
  simp only [hor4,coeff_add,coeff_C_succ,coeff_X_mul,zero_add,coeff_C_zero]

def exprGate (d a b cc ic ci ii : Expr) : Expr :=
  .plus (.minus (.times (.times d d) cc) (.times d (.plus (.times a ic) (.times b ci)))) (.times (.times a b) ii)

def gateAt (j : Placement) (a b : ℤ) : Expr :=
  let E:=fun c=>Expr.atom (svalue c a b)
  match j with
  | .early=>exprGate (E dataNN) (E dataNCN) (E dataNNC) (E dataNCC) (E dataNC) (E dataNC) (E dataN)
  | .central=>exprGate (E dataNN) (E dataCNN) (E dataNNC) (E dataCNC) (E dataNC) (E dataCN) (E dataN)
  | .late=>exprGate (E dataNN) (E dataCNN) (E dataNCN) (E dataCCN) (E dataCN) (E dataCN) (E dataN)

theorem read_gateAt (j : Placement) (a b : ℤ) (g : K) :
    Packing.read g (gateAt j a b)=marked j g (a:K) (b:K) := by
  cases j <;> simp only [gateAt,exprGate,Packing.read,local_both,marked,gateWith,clearGate,pow_two]

end RKResearch.Certified.Graded.DepthEight.MarkedProjection
