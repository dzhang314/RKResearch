module

public import RKCert.ReviewedNative.SDIRK8SignedSevenData1
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.SignedNodal
open ThreeClocks DepthEight.ShortFace DepthEight.LostHead OrientedPencil IntegerPolyRootReplay IntegerPolyRootReplay.Packing

variable {K : Type*} [Field K]

theorem original_base10 (g y : K) : baseRead g (g*1) (g*y) 0=seqRead g y base10 := by
  simp [baseRead,five,ScaledNodalQuadrature.read,ScaledNodalQuadrature.weight,seqRead,hor10,values,base10,IntegerPolyRootReplay.eval]
  ring

theorem original_base11 (g y : K) : baseRead g (g*1) (g*y) 1=seqRead g y base11 := by
  simp [baseRead,five,ScaledNodalQuadrature.read,ScaledNodalQuadrature.weight,seqRead,hor10,values,base11,IntegerPolyRootReplay.eval]
  ring

theorem original_base12 (g y : K) : baseRead g (g*1) (g*y) 2=seqRead g y base12 := by
  simp [baseRead,five,ScaledNodalQuadrature.read,ScaledNodalQuadrature.weight,seqRead,hor10,values,base12,IntegerPolyRootReplay.eval]
  ring

end RKResearch.Certified.Graded.DepthNine.SignedNodal
