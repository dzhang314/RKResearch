module

public import RKCert.ReviewedNative.SDIRK8SignedSevenIntegerData1
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.SignedNodal
open ThreeClocks DepthEight.ShortFace DepthEight.LostHead OrientedPencil IntegerPolyRootReplay IntegerPolyRootReplay.Packing

def combine1 : Expr := .plus (.times (.atom left1) (.atom target1))
  (.times (.atom right1) (.times (.atom pencilThree1) (.atom pencilTwelve1)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem bez_integer1 : equalCheck 26387242987402076860897009074091800813514896008193582461300996140141119992314547440979917645367013268689534694829940122478375954983690840916802053624584843572541307297926378387436083756979037472381418565018178534826500358795514353192578529881542823311551946156367009962974566809553199887160901015096843724788116344414489186773097449031109251664049166307037181608576755483903358599997153988534543535243252355538354176 combine1 (.atom [scalar1])=true := by decide

theorem target_impossible1 {K : Type*} [Field K] [CharZero K] (g : K) (z : eval target1 g=0)
    (f : eval pencilThree1 g=0 ∨ eval pencilTwelve1 g=0) : False := by
  have e:=eq_of_packed g bez_integer1
  change eval left1 g*eval target1 g+eval right1 g*(eval pencilThree1 g*eval pencilTwelve1 g)=_ at e
  rw [z,mul_zero,mul_eq_zero.mpr f,mul_zero,zero_add] at e
  change (0:K)=(scalar1:K)+g*0 at e
  norm_num [scalar1] at e

end RKResearch.Certified.Graded.DepthNine.SignedNodal
