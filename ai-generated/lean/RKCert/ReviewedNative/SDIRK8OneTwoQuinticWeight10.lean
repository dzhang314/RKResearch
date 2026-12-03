module

public import RKCert.ReviewedNative.SDIRK8OneTwoQuinticData

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo.Squared
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing IntegerPolyRootReplay.RationalCircuit
open RKCert.Portable.SDIRK8DepthSevenRealDiagonals

private def tweightSquare10 : Term := .plus 181173170488429556522223414048806792096855069728975012024249327135669193990733493117366481603863246436317102673825080513984621524668381408938387555263864491727751398912499075095233865577391737981043661720748230588888927671233969834071324000000000000000000000000000000000000000000 (.coeff (36) (.times (.plus 2551163426717591699921978307979891127696801780000999027327322856508400000000000000000000000000000000000000 (.atom (oneSmall)) (.coeff (-1) (.atom (yAtom 0)))) (.times (.atom (nuAtom 0)) (.atom (nuAtom 0))))) (.coeff (-1) (.atom (wSquare1 0)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem chkweightSquare10 : ok tweightSquare10=true ∧ decodedCheck 2481444405237293024522123414841672310499015390221286965684679114914800658148136209967670307572442098818402675140924694011541263162690035082850433970851259413462669732425026976054473721900363814943542342316553547671245021139990920750370622011289181778843962880447187621245006700760902310530239303562860203229682021666321878678011521217520942218036186902460142827204399278296399872 42 (num tweightSquare10) d42=true := by decide

theorem weightSquare10 {K : Type*} [Field K] [CharZero K] (g : K) (root : eval d42 g=0) :
    36*(x g 0)^1*(nu g 0)^2=(wSquare1 0).value g := by
  have e:=zero_of_check tweightSquare10 g root chkweightSquare10.1 chkweightSquare10.2
  change (((36:Int):K)*((((oneSmall).value g+((-1:Int):K)*((yAtom 0).value g))*((nuAtom 0).value g*(nuAtom 0).value g)))+((-1:Int):K)*((wSquare1 0).value g))=0 at e
  simp at e
  dsimp only [x,y,nu]
  linear_combination e

end RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo.Squared
