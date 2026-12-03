module

public import RKCert.ReviewedNative.SDIRK8NodalInteger1
public import RKCert.ReviewedNative.SDIRK8NodalRows1
public import RKCert.ReviewedNative.SDIRK8NodalProduct1

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.OrdinaryNodal
open ThreeClocks OrientedPencil DepthEight.LostHead DepthEight.ShortFace IntegerPolyRootReplay IntegerPolyRootReplay.Packing

variable {K : Type*} [Field K] [CharZero K]

theorem impossible_phase1 (g y d : K) (ng : g≠0) (m : rawM g (g*1) (g*y)=0)
    (phase : IntegerPolyRootReplay.eval pencilThree1 g=0 ∨ IntegerPolyRootReplay.eval pencilTwelve1 g=0)
    (pair : MomentPair (2*g) d g (g*y)) : False := by
  have paid:=mass1 g y
  rw [m,mul_zero] at paid
  have hm:=(mul_eq_zero.mp paid.symm).resolve_left (pow_ne_zero 6 ng)
  have rh:=spacing_critical1 g y d pair
  change hor10 y (values g critical1)=0 at rh
  have zz : hor10 y (values g zeroSeq)=0:=by simp [hor10,values,zeroSeq,IntegerPolyRootReplay.eval]
  have q:=original_sum g y m1 shiftU1 critical1 shiftV1 zeroSeq zeroSeq nodalTarget1
    (fun i=>eq_of_packed g (original_rows1 i))
  rw [hm,rh,zz,zero_mul,zero_mul,zero_mul,add_zero,add_zero] at q
  exact target_escape1 g q.symm phase

end RKResearch.Certified.Graded.DepthNine.OrdinaryNodal
