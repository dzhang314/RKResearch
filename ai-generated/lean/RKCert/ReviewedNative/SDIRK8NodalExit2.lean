module

public import RKCert.ReviewedNative.SDIRK8NodalInteger2
public import RKCert.ReviewedNative.SDIRK8NodalRows2
public import RKCert.ReviewedNative.SDIRK8NodalProduct2

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.OrdinaryNodal
open ThreeClocks OrientedPencil DepthEight.LostHead DepthEight.ShortFace IntegerPolyRootReplay IntegerPolyRootReplay.Packing

variable {K : Type*} [Field K] [CharZero K]

theorem impossible_phase2 (g y d : K) (ng : g≠0) (m : rawM g (g*2) (g*y)=0)
    (phase : IntegerPolyRootReplay.eval pencilThree2 g=0 ∨ IntegerPolyRootReplay.eval pencilTwelve2 g=0)
    (pair : MomentPair g d g (g*y)) : False := by
  have paid:=mass2 g y
  rw [m,mul_zero] at paid
  have hm:=(mul_eq_zero.mp paid.symm).resolve_left (pow_ne_zero 6 ng)
  have rh:=spacing_critical2 g y d pair
  change hor10 y (values g critical2)=0 at rh
  have zz : hor10 y (values g zeroSeq)=0:=by simp [hor10,values,zeroSeq,IntegerPolyRootReplay.eval]
  have q:=original_sum g y m2 shiftU2 critical2 shiftV2 zeroSeq zeroSeq nodalTarget2
    (fun i=>eq_of_packed g (original_rows2 i))
  rw [hm,rh,zz,zero_mul,zero_mul,zero_mul,add_zero,add_zero] at q
  exact target_escape2 g q.symm phase

end RKResearch.Certified.Graded.DepthNine.OrdinaryNodal
