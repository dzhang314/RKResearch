module

public import RKCert.ReviewedNative.SDIRK8SignedFiveCalibrationData

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo.Squared
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing IntegerPolyRootReplay.RationalCircuit
open RKCert.Portable.SDIRK8DepthSevenRealDiagonals

private def tsecondHead : Term := .plus 6508434829821444875799174073564238939662867301323904792188986282489199334538478368355146158111246138088676147753878287046418616239270560000000000000000000000000000000000000000000000000000000000000000000000000000 (.atom (rAtom 1)) (.coeff (-1) (.plus 6508434829821444875799174073564238939662867301323904792188986282489199334538478368355146158111246138088676147753878287046418616239270560000000000000000000000000000000000000000000000000000000000000000000000000000 (.coeff (2) (.plus 2551163426717591699921978307979891127696801780000999027327322856508400000000000000000000000000000000000000 (.times (.atom (diagSmall)) (.atom (yAtom 1))) (.times (.plus 2551163426717591699921978307979891127696801780000999027327322856508400000000000000000000000000000000000000 (.atom (yAtom 1)) (.coeff (-1) (.atom (diagSmall)))) (.atom (diagSmall))))) (.coeff (-1) (.times (.atom (yAtom 1)) (.atom (yAtom 1))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem chksecondHead : ok tsecondHead=true ∧ decodedCheck 685765508599211085406992031398401158759299079491541508764000248557024672719959118395646962442045349201660590667234013968119772982843080987903012964780708787451812337588750783066948774723991753080189067657794974398949244241113521123786594812548932026532556574571938698730267509225767960757581162756440064 41 (num tsecondHead) d42=true := by decide

theorem secondHead {K : Type*} [Field K] [CharZero K] (g : K) (root : eval d42 g=0) :
    (rAtom 1).value g=CubicReads.firstQuadratic g ((yAtom 1).value g) := by
  have e:=zero_of_check tsecondHead g root chksecondHead.1 chksecondHead.2
  change ((rAtom 1).value g+((-1:Int):K)*((((2:Int):K)*((((diagSmall).value g*(yAtom 1).value g)+(((yAtom 1).value g+((-1:Int):K)*((diagSmall).value g))*(diagSmall).value g)))+((-1:Int):K)*(((yAtom 1).value g*(yAtom 1).value g)))))=0 at e
  simp at e
  unfold CubicReads.firstQuadratic
  linear_combination e

end RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo.Squared
