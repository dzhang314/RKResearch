module

public import RKCert.ReviewedNative.SDIRK8OneTwoQuinticData

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo.Squared
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing IntegerPolyRootReplay.RationalCircuit
open RKCert.Portable.SDIRK8DepthSevenRealDiagonals

private def tweightSquare03 : Term := .plus 4306739670342100640068298884675238414811714698852123355374921768093581805746694577356965974081713661455911161853775375317499639928077014786748915980082587905174959934316928006616661068033223256083219300366973041621228789356118888023625948159953080349992954319029223923485262394031250 (.coeff (36) (.times (.atom (oneSmall)) (.times (.atom (nuAtom 3)) (.atom (nuAtom 3))))) (.coeff (-1) (.atom (wSquare0 3)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem chkweightSquare03 : ok tweightSquare03=true ∧ decodedCheck 166526915114630385310803845237825368617844195956267276885105797606457728954773764768195831067717186957478745823268496124662137059973175438530238505690837132206786072150227525532370933594585336807567350728763036979387098834360775661871400022151012164667717582164978573256614665360452089674659597310254700829553091555250248336427174967819727328462048813915778990411435531368891250699665408 41 (num tweightSquare03) d42=true := by decide

theorem weightSquare03 {K : Type*} [Field K] [CharZero K] (g : K) (root : eval d42 g=0) :
    36*(x g 3)^0*(nu g 3)^2=(wSquare0 3).value g := by
  have e:=zero_of_check tweightSquare03 g root chkweightSquare03.1 chkweightSquare03.2
  change (((36:Int):K)*(((oneSmall).value g*((nuAtom 3).value g*(nuAtom 3).value g)))+((-1:Int):K)*((wSquare0 3).value g))=0 at e
  simp at e
  dsimp only [x,y,nu]
  linear_combination e

end RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo.Squared
