module

public import RKCert.ReviewedNative.SDIRK8NodalUnivariate1
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.OrdinaryNodal
open ThreeClocks OrientedPencil DepthEight.LostHead DepthEight.ShortFace IntegerPolyRootReplay IntegerPolyRootReplay.Packing

def bezLeft1 : Expr := .plus (.times (.atom euclidL1) (.atom nodalTarget1))
  (.times (.atom euclidR1) (.times (.atom pencilThree1) (.atom pencilTwelve1)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem original_integer1 :
    equalCheck 33092614217022471475932033729198030807494761133788655648901473717785246862200720274633934245399463386817247191984023571961978428570102703201370268043723041915526018424116219997952202496399003757359163021705285189915435231890042630309722208602599598561875605352485176363916877712938051388014133656702904714774440277391020382638781414181442119162732724260174153787471672995154970821333463361689864799092917367527366250207704941934180711579956885406109386355950886124776576701143879894758560872168377675232950827602592458685487101202793470605532697770382783831596648586683627115156806122091470999750201194097725026540191744 bezLeft1 (.atom [constant1])=true := by decide

theorem target_escape1 {K : Type*} [Field K] [CharZero K] (g : K)
    (z : IntegerPolyRootReplay.eval nodalTarget1 g=0)
    (phase : IntegerPolyRootReplay.eval pencilThree1 g=0 ∨ IntegerPolyRootReplay.eval pencilTwelve1 g=0) : False := by
  have p:=eq_of_packed g original_integer1
  change IntegerPolyRootReplay.eval euclidL1 g*IntegerPolyRootReplay.eval nodalTarget1 g+
    IntegerPolyRootReplay.eval euclidR1 g*(IntegerPolyRootReplay.eval pencilThree1 g*IntegerPolyRootReplay.eval pencilTwelve1 g)=_ at p
  rw [z,mul_zero,mul_eq_zero.mpr phase,mul_zero,zero_add] at p
  change (0:K)=(constant1:K)+g*0 at p
  norm_num [constant1] at p

end RKResearch.Certified.Graded.DepthNine.OrdinaryNodal
