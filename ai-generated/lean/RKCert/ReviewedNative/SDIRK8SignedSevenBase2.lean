module

public import RKCert.ReviewedNative.SDIRK8SignedSevenData2
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.SignedNodal
open ThreeClocks DepthEight.ShortFace DepthEight.LostHead OrientedPencil IntegerPolyRootReplay IntegerPolyRootReplay.Packing

variable {K : Type*} [Field K]

theorem original_base20 (g y : K) : baseRead g (g*2) (g*y) 0=seqRead g y base20 := by
  simp [baseRead,five,ScaledNodalQuadrature.read,ScaledNodalQuadrature.weight,seqRead,hor10,values,base20,IntegerPolyRootReplay.eval]
  ring

theorem original_base21 (g y : K) : baseRead g (g*2) (g*y) 1=seqRead g y base21 := by
  simp [baseRead,five,ScaledNodalQuadrature.read,ScaledNodalQuadrature.weight,seqRead,hor10,values,base21,IntegerPolyRootReplay.eval]
  ring

theorem original_base22 (g y : K) : baseRead g (g*2) (g*y) 2=seqRead g y base22 := by
  simp [baseRead,five,ScaledNodalQuadrature.read,ScaledNodalQuadrature.weight,seqRead,hor10,values,base22,IntegerPolyRootReplay.eval]
  ring

end RKResearch.Certified.Graded.DepthNine.SignedNodal
