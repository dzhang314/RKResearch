module

public import RKCert.ReviewedNative.SDIRK8NineFit1D12Step0
public import RKCert.ReviewedNative.SDIRK8NineFit1D12Step1
public import RKCert.ReviewedNative.SDIRK8NineFit1D12Step2
public import RKCert.ReviewedNative.SDIRK8NineFit1D12Step3
public import RKCert.ReviewedNative.SDIRK8NineFit1D12Step4
public import RKCert.ReviewedNative.SDIRK8NineFit1D12Step5
public import RKCert.ReviewedNative.SDIRK8NineFit1D12Step6
public import RKCert.ReviewedNative.SDIRK8NineFit1D12Step7
public import RKCert.ReviewedNative.QuadraticPackedMomentPowers
public import RKCert.ReviewedNative.SDIRK8NinePhysicalSquareReads
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.ClosedFiber.Frame1D12
open ThreeClocks DepthEight.LostHead DepthEight.ShortFace OrientedPencil IntegerPolyRootReplay QuadraticPackedRead

open MarkedQuadrature MarkedQuadrature.NineFit OriginalMarkFit
variable {K : Type*} [Field K] [CharZero K] {g y z : K}

private theorem power_transition (p : Section pencilTwelve1 law yr g y z) (k : Fin 8) (i : Fin 9) :
    val (cpow (k.val+1) i) g z=val (cpow k.val i) g z*val (sites i) g z := by
  fin_cases k
  · exact (reflect_eq _ _ _ g z p.base (power_step_0 i)).symm.trans (prod_val _ _ _ _ _ p.quadratic)
  · exact (reflect_eq _ _ _ g z p.base (power_step_1 i)).symm.trans (prod_val _ _ _ _ _ p.quadratic)
  · exact (reflect_eq _ _ _ g z p.base (power_step_2 i)).symm.trans (prod_val _ _ _ _ _ p.quadratic)
  · exact (reflect_eq _ _ _ g z p.base (power_step_3 i)).symm.trans (prod_val _ _ _ _ _ p.quadratic)
  · exact (reflect_eq _ _ _ g z p.base (power_step_4 i)).symm.trans (prod_val _ _ _ _ _ p.quadratic)
  · exact (reflect_eq _ _ _ g z p.base (power_step_5 i)).symm.trans (prod_val _ _ _ _ _ p.quadratic)
  · exact (reflect_eq _ _ _ g z p.base (power_step_6 i)).symm.trans (prod_val _ _ _ _ _ p.quadratic)
  · exact (reflect_eq _ _ _ g z p.base (power_step_7 i)).symm.trans (prod_val _ _ _ _ _ p.quadratic)

theorem actual_powers (p : Section pencilTwelve1 law yr g y z) (k : ℕ) (hk : k≤8) (i : Fin 9) :
    val (cpow k i) g z=val (sites i) g z^k :=
  powers_of_steps (n:=8) (fun j l=>val (cpow j l) g z) (fun l=>val (sites l) g z)
    (fun _=>by simp [cpow,castP_val,eval]) (power_transition p) k hk i

end RKResearch.Certified.Graded.DepthNine.ClosedFiber.Frame1D12
