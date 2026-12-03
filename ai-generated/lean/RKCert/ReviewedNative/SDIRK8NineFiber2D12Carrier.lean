module

public import RKCert.ReviewedNative.SDIRK8NineFiber2D12
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.ClosedFiber.Frame2D12
open DepthEight.LostHead DepthEight.ShortFace OrientedPencil IntegerPolyRootReplay IntegerPolyRootReplay.Packing QuadraticPackedRead

variable {K : Type*} [Field K] [CharZero K]

theorem actual_section (g y : K) (ng : g≠0) (m : rawM g (g*2) (g*y)=0)
    (l : shortL g (g*2) (g*y)=0) (factor : eval pencilTwelve2 g=0) :
    ∃z : K,Section pencilTwelve2 law yr g y z := by
  have mp:=mass2 g y
  rw [m,mul_zero] at mp
  have hm:=(mul_eq_zero.mp mp.symm).resolve_left (pow_ne_zero 6 ng)
  have hl:=(read_det2 g y).symm.trans (gate_two g y ng l)
  have pad : hor10 y (values g pencilL2)=hor4 y (values g pencilL2):=by
    simp [hor10,hor4,values,pencilL2,IntegerPolyRootReplay.eval]
  have root:=two_cubics_restrict g y m2 u pencilL2 v w target pencilTwelve2 149440435200
    (by norm_num) factor hm (pad.trans hl) (fun i=>eq_of_packed g (original_rows i))
  refine ⟨0,factor,by simp [holds,law,eval],?_⟩
  simp [yr,val,atom,Packing.read]
  simp [hor12,values,target,eval] at root
  linear_combination root

end RKResearch.Certified.Graded.DepthNine.ClosedFiber.Frame2D12
