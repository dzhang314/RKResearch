module

public import RKCert.ReviewedNative.SDIRK8SignedSevenIntegerData2
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.SignedNodal
open ThreeClocks DepthEight.ShortFace DepthEight.LostHead OrientedPencil IntegerPolyRootReplay IntegerPolyRootReplay.Packing

def combine2 : Expr := .plus (.times (.atom left2) (.atom target2))
  (.times (.atom right2) (.times (.atom pencilThree2) (.atom pencilTwelve2)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem bez_integer2 : equalCheck 8609239728192875309033688848026317741789962372724344960866618408200370345620872809698742268618023086643185459515980793894292463645408330512495804941364358672329751735827995440442339948260027561953233532209528263115672842634120284604946286883018983292367591887869716989357289293891350690398620386238823937277993356373135681446113758102659457217956755570518130688 combine2 (.atom [scalar2])=true := by decide

theorem target_impossible2 {K : Type*} [Field K] [CharZero K] (g : K) (z : eval target2 g=0)
    (f : eval pencilThree2 g=0 ∨ eval pencilTwelve2 g=0) : False := by
  have e:=eq_of_packed g bez_integer2
  change eval left2 g*eval target2 g+eval right2 g*(eval pencilThree2 g*eval pencilTwelve2 g)=_ at e
  rw [z,mul_zero,mul_eq_zero.mpr f,mul_zero,zero_add] at e
  change (0:K)=(scalar2:K)+g*0 at e
  norm_num [scalar2] at e

end RKResearch.Certified.Graded.DepthNine.SignedNodal
