module

public import RKCert.ReviewedNative.SDIRK8NodalUnivariate2
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.OrdinaryNodal
open ThreeClocks OrientedPencil DepthEight.LostHead DepthEight.ShortFace IntegerPolyRootReplay IntegerPolyRootReplay.Packing

def bezLeft2 : Expr := .plus (.times (.atom euclidL2) (.atom nodalTarget2))
  (.times (.atom euclidR2) (.times (.atom pencilThree2) (.atom pencilTwelve2)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem original_integer2 :
    equalCheck 11056096430494117248508830519379695177857353193066678562061972488950142437440347144741773070804903402013348979920612170754591791954364012842317232685387056562698849312545754688133831938686519319291297501523428571186664165950161330599020675978909469089371781269182810684095073609922096024243068247962639199331436596975390743020579069274269527692549154831400064410188637040094087279104338977273488739304373367277507274267313279669197166667012848539703675430880952197246051759099148853133067022709331937367957325144770850485409483753396666690767024207230529043428202774528 bezLeft2 (.atom [constant2])=true := by decide

theorem target_escape2 {K : Type*} [Field K] [CharZero K] (g : K)
    (z : IntegerPolyRootReplay.eval nodalTarget2 g=0)
    (phase : IntegerPolyRootReplay.eval pencilThree2 g=0 ∨ IntegerPolyRootReplay.eval pencilTwelve2 g=0) : False := by
  have p:=eq_of_packed g original_integer2
  change IntegerPolyRootReplay.eval euclidL2 g*IntegerPolyRootReplay.eval nodalTarget2 g+
    IntegerPolyRootReplay.eval euclidR2 g*(IntegerPolyRootReplay.eval pencilThree2 g*IntegerPolyRootReplay.eval pencilTwelve2 g)=_ at p
  rw [z,mul_zero,mul_eq_zero.mpr phase,mul_zero,zero_add] at p
  change (0:K)=(constant2:K)+g*0 at p
  norm_num [constant2] at p

end RKResearch.Certified.Graded.DepthNine.OrdinaryNodal
