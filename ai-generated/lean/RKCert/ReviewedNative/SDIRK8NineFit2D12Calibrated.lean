module

public import RKCert.ReviewedNative.SDIRK8NineFit2D12MomentRead
public import RKCert.ReviewedNative.SDIRK8NineFit2D12Early
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.ClosedFiber.Frame2D12
open ThreeClocks DepthEight.LostHead DepthEight.ShortFace OrientedPencil IntegerPolyRootReplay QuadraticPackedRead

open MarkedQuadrature MarkedQuadrature.NineFit OriginalMarkFit
variable {K : Type*} [Field K] [CharZero K] {g y z : K}

theorem original_calibration (p : Section pencilTwelve2 law yr g y z) :
    Calibration 0 (fun i=>val (sites i) g z) (earlyFactor g (g*2))
      (fun i=>val (wZero i) g z) (fun i=>val (wSlope i) g z)
      (fun i=>val (hZero i) g z) (fun i=>val (hSlope i) g z) := by
  have remaining : ∀i : Fin 9,i≠(0:Fin 9)→i∉late→i=1 ∨ i=2 ∨ i=3:=by decide
  have shift : ((2:ℤ):K)=(2:K):=by norm_num
  have opening (i : Fin 9) : val (openForm law 2 i) g z=earlyFactor g (g*2) i:=by
    change val _ _ _=Graded.DelayedRatio.Factor g (g*2) i.val
    simpa only [shift] using openForm_val law 2 i g z p.quadratic
  have transfer (w h : Form) (i : Fin 9) (checked : val (prod law (openForm law 2 i) w) g z=val h g z) :
      val h g z=earlyFactor g (g*2) i*val w g z:=by
    rw [←checked,prod_val _ _ _ _ _ p.quadratic,opening]
  refine ⟨actual_wZero p,actual_wSlope p,actual_hZero p,actual_hSlope p,?_,?_⟩
  · intro i ne outside
    rcases remaining i ne outside with rfl|rfl|rfl
    · exact transfer _ _ _ (reflect_eq _ _ _ g z p.base hZero_known_1)
    · exact transfer _ _ _ (reflect_eq _ _ _ g z p.base hZero_known_2)
    · exact transfer _ _ _ (reflect_eq _ _ _ g z p.base hZero_known_3)
  · intro i ne outside
    rcases remaining i ne outside with rfl|rfl|rfl
    · exact transfer _ _ _ (reflect_eq _ _ _ g z p.base hSlope_known_1)
    · exact transfer _ _ _ (reflect_eq _ _ _ g z p.base hSlope_known_2)
    · exact transfer _ _ _ (reflect_eq _ _ _ g z p.base hSlope_known_3)

end RKResearch.Certified.Graded.DepthNine.ClosedFiber.Frame2D12
