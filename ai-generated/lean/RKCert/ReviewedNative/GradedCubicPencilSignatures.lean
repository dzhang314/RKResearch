module

public import RKCert.ReviewedNative.GradedAdjacentSingletonPencil
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Genuine three-step cubic columns and rows. Clock centers remove an
entire singleton, so these supports allow skipped edges, repeated clock
values and zero coordinates on either side. -/
namespace RKResearch.Certified.GradedPathHeight.CubicPencil
open scoped Matrix
variable {I R T : Type*}
def triple (a b c : T) : Fin 3→T := Fin.cases a (Fin.cases b (fun _=>c))

theorem triple_forall {P : T→Prop} {a b c : T} (ha : P a) (hb : P b) (hc : P c) :
    ∀i,P (triple a b c i) := by
  intro i
  fin_cases i
  · exact ha
  · exact hb
  · exact hc

variable [Fintype I] [DecidableEq I] [CommRing R]
variable {N : Matrix I I R} {b : I→R} {H : ℕ}

def cols (N : Matrix I I R) (c z : I→R) (i j : I) : Fin 3→I→R :=
  let v:=N *ᵥ z
  let w:=fun k=>(c k-c i)*v k
  triple (N^3 *ᵥ z) (N *ᵥ w) (fun k=>(c k-c j)*w k)

def rows (N : Matrix I I R) (c r : I→R) (i j : I) : Fin 3→I→R :=
  let v:=r ᵥ* N
  let w:=fun k=>v k*(c k-c i)
  triple (r ᵥ* N^3) (w ᵥ* N) (fun k=>w k*(c k-c j))

theorem cols_start (D : Profile N b H) {a : ℕ} {i j : I} (c z : I→R)
    (hz : D.Col a z) (hi : D.Alone (a+1) i) (hj : D.Alone (a+2) j) :
    ∀t,D.Col (a+3) (cols N c z i j t) := by
  have v : D.Col (a+1) (N *ᵥ z):=by simpa only [pow_one] using D.col_power hz 1
  have w:=D.mark_col (c:=fun k=>c k-c i) v (fun k ak e=>sub_eq_zero.mpr (congrArg c (hi.2.2 k ak e)))
  apply triple_forall
  · exact D.col_power hz 3
  · simpa only [pow_one] using D.col_power w 1
  · exact D.mark_col w (fun k ak e=>sub_eq_zero.mpr (congrArg c (hj.2.2 k ak e)))

theorem rows_end (D : Profile N b H) {a : ℕ} {i j : I} (c r : I→R)
    (hr : D.Row (a+3) r) (hi : D.Alone (a+2) i) (hj : D.Alone (a+1) j) :
    ∀t,D.Row a (rows N c r i j t) := by
  have v : D.Row (a+2) (r ᵥ* N):=by simpa only [pow_one] using D.row_power (c:=a+2) (n:=1) hr
  have w:=D.mark_row (c:=fun k=>c k-c i) v (fun k ak e=>sub_eq_zero.mpr (congrArg c (hi.2.2 k ak e)))
  apply triple_forall
  · exact D.row_power (n:=3) hr
  · simpa only [pow_one] using D.row_power (c:=a) (n:=1) w
  · exact D.mark_row w (fun k ak e=>sub_eq_zero.mpr (congrArg c (hj.2.2 k ak e)))

end RKResearch.Certified.GradedPathHeight.CubicPencil
