module

public import RKCert.ReviewedNative.SDIRK8NineFiber1D12
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.ClosedFiber.Frame1D12
open DepthEight.LostHead DepthEight.ShortFace OrientedPencil IntegerPolyRootReplay IntegerPolyRootReplay.Packing QuadraticPackedRead

variable {K : Type*} [Field K] [CharZero K]

theorem actual_section (g y : K) (ng : g≠0) (m : rawM g (g*1) (g*y)=0)
    (l : shortL g (g*1) (g*y)=0) (factor : eval pencilTwelve1 g=0) :
    ∃z : K,Section pencilTwelve1 law yr g y z := by
  have mp:=mass1 g y
  rw [m,mul_zero] at mp
  have hm:=(mul_eq_zero.mp mp.symm).resolve_left (pow_ne_zero 6 ng)
  have hl:=(read_det1 g y).symm.trans (gate_one g y ng l)
  have pad : hor10 y (values g pencilL1)=hor4 y (values g pencilL1):=by
    simp [hor10,hor4,values,pencilL1,IntegerPolyRootReplay.eval]
  have root:=two_cubics_restrict g y m1 u pencilL1 v w target pencilTwelve1 24419056565390147584
    (by norm_num) factor hm (pad.trans hl) (fun i=>eq_of_packed g (original_rows i))
  refine ⟨0,factor,by simp [holds,law,eval],?_⟩
  change (eval numP g+0*eval [] g)/(144:K)=y
  apply (div_eq_iff (by norm_num)).mpr
  simp only [hor12,values,target,eval,Int.cast_neg,Int.cast_ofNat,mul_zero,add_zero] at root
  simpa only [zero_mul,add_zero] using (show eval numP g=y*(144:K) by linear_combination root)

end RKResearch.Certified.Graded.DepthNine.ClosedFiber.Frame1D12
