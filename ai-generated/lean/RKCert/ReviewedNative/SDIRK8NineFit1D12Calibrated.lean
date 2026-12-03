module

public import RKCert.ReviewedNative.SDIRK8NineFit1D12MomentRead
public import RKCert.ReviewedNative.SDIRK8NineFit1D12Early
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.ClosedFiber.Frame1D12
open ThreeClocks DepthEight.LostHead DepthEight.ShortFace OrientedPencil IntegerPolyRootReplay QuadraticPackedRead

open MarkedQuadrature MarkedQuadrature.NineFit OriginalMarkFit
variable {K : Type*} [Field K] [CharZero K] {g y z : K}

theorem original_calibration (p : Section pencilTwelve1 law yr g y z) :
    Calibration 1 (fun i=>val (sites i) g z) (earlyFactor g (g*1))
      (fun i=>val (wZero i) g z) (fun i=>val (wSlope i) g z)
      (fun i=>val (hZero i) g z) (fun i=>val (hSlope i) g z) := by
  have remaining : ∀i : Fin 9,i≠(1:Fin 9)→i∉late→i=0 ∨ i=2 ∨ i=3:=by decide
  have shift : ((1:ℤ):K)=(1:K):=by norm_num
  have opening (i : Fin 9) : val (openForm law 1 i) g z=earlyFactor g (g*1) i:=by
    change val _ _ _=Graded.DelayedRatio.Factor g (g*1) i.val
    simpa only [shift] using openForm_val law 1 i g z p.quadratic
  have transfer (w h : Form) (i : Fin 9) (checked : val (prod law (openForm law 1 i) w) g z=val h g z) :
      val h g z=earlyFactor g (g*1) i*val w g z:=by
    rw [←checked,prod_val _ _ _ _ _ p.quadratic,opening]
  refine ⟨actual_wZero p,actual_wSlope p,actual_hZero p,actual_hSlope p,?_,?_⟩
  · intro i ne outside
    rcases remaining i ne outside with rfl|rfl|rfl
    · exact transfer _ _ _ (reflect_eq _ _ _ g z p.base hZero_known_0)
    · exact transfer _ _ _ (reflect_eq _ _ _ g z p.base hZero_known_2)
    · exact transfer _ _ _ (reflect_eq _ _ _ g z p.base hZero_known_3)
  · intro i ne outside
    rcases remaining i ne outside with rfl|rfl|rfl
    · exact transfer _ _ _ (reflect_eq _ _ _ g z p.base hSlope_known_0)
    · exact transfer _ _ _ (reflect_eq _ _ _ g z p.base hSlope_known_2)
    · exact transfer _ _ _ (reflect_eq _ _ _ g z p.base hSlope_known_3)

end RKResearch.Certified.Graded.DepthNine.ClosedFiber.Frame1D12
