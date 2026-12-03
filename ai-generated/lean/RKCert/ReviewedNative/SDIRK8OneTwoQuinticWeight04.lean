module

public import RKCert.ReviewedNative.SDIRK8OneTwoQuinticData

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo.Squared
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing IntegerPolyRootReplay.RationalCircuit
open RKCert.Portable.SDIRK8DepthSevenRealDiagonals

private def tweightSquare04 : Term := .plus 2735820197793808022962900471595579658055054898957674574011856624080869099309286598731177238548578775642825508575632781137820821736636237802663401981648406598422235901915574958432323557710134704718292830829575684180464420855304366991457696321419211481758352756335925610675500255367784269686235315271790803265625 (.coeff (36) (.times (.atom (oneSmall)) (.times (.atom (nuAtom 4)) (.atom (nuAtom 4))))) (.coeff (-1) (.atom (wSquare0 4)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem chkweightSquare04 : ok tweightSquare04=true ∧ decodedCheck 402637374685700635694839615998715222374189697390649146443191469423540038945229300552061731649276935862572245709685365638402953414668134169262726648324353692207966725127050451468446102248825645025351235428133827740882879009941320086556679227928815052971678865911361846358864849999285886950086990586804866406068669806129290569657859024522541071533953343308062463509777152769521463012651885811379143298999822319616 41 (num tweightSquare04) d42=true := by decide

theorem weightSquare04 {K : Type*} [Field K] [CharZero K] (g : K) (root : eval d42 g=0) :
    36*(x g 4)^0*(nu g 4)^2=(wSquare0 4).value g := by
  have e:=zero_of_check tweightSquare04 g root chkweightSquare04.1 chkweightSquare04.2
  change (((36:Int):K)*(((oneSmall).value g*((nuAtom 4).value g*(nuAtom 4).value g)))+((-1:Int):K)*((wSquare0 4).value g))=0 at e
  simp at e
  dsimp only [x,y,nu]
  linear_combination e

end RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo.Squared
