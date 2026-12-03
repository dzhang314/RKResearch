module

public import RKCert.ReviewedNative.SDIRK8NineClock1D12Rows
public import RKCert.ReviewedNative.SDIRK8NineClock1D12Gaps
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.ClosedFiber.Frame1D12
open ThreeClocks DepthEight.LostHead DepthEight.ShortFace OrientedPencil IntegerPolyRootReplay QuadraticPackedRead

variable {K : Type*} [Field K] [CharZero K]

theorem clock_model {c : Fin 10→K} {g y z : K} (p : Section pencilTwelve1 law yr g y z)
    (shape : LostTen c g (g*1) (g*y)) (rep : c 4=(3-(1:K))*g) :
    c ∘ (4:Fin 10).succAbove=fun i=>val (sites i) g z := by
  have den:=pair1S_0 g y
  have num:=pair1S_1 g y
  change 161280*stamp1 g (g*1) (g*y)=g^6*input p1S g y 1 at num
  have paid:=reflect_eq _ _ _ g z p.base middle_row
  rw [prod_val _ _ _ _ _ p.quadratic,fourRead_val _ _ _ _ _ p.quadratic,
    fourRead_val _ _ _ _ _ p.quadratic,p.opposite] at paid
  have mid:=original_middle shape.middle shape.live (by norm_num : (161280:K)≠0) den num paid
  have shift : ((1:ℤ):K)=(1:K):=by norm_num
  have step:=clockForm_original (L:=law) (x:=(1:ℤ)) (Y:=yr) (M:=sites 4) (c:=c) (g:=g) (y:=y) (z:=z)
    (by rw [shift];exact shape) (by rw [shift];exact rep) p.quadratic p.opposite mid
  exact step.trans (funext (fun i=>reflect_eq _ _ _ g z p.base (site_rows i)))

theorem all_distinct {g y z : K} (p : Section pencilTwelve1 law yr g y z) :
    Function.Injective (fun i=>val (sites i) g z) := by
  apply separated law sites g z p.quadratic
  intro i vanished
  have eq:=reflect_eq _ _ _ g z p.base (gap_rows i)
  rw [prod_val _ _ _ _ _ p.quadratic,vanished,mul_zero,castP_val] at eq
  simp [eval] at eq

end RKResearch.Certified.Graded.DepthNine.ClosedFiber.Frame1D12
