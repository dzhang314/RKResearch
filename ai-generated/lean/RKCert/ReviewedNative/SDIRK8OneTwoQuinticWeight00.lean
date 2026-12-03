module

public import RKCert.ReviewedNative.SDIRK8OneTwoQuinticData

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo.Squared
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing IntegerPolyRootReplay.RationalCircuit
open RKCert.Portable.SDIRK8DepthSevenRealDiagonals

private def tweightSquare00 : Term := .plus 71015901447573172868529395751441704947961320760604978404656355134015898972939700693786973672140401238140516949762788331211630385330984342975539161445040958386378694893610000 (.coeff (36) (.times (.atom (oneSmall)) (.times (.atom (nuAtom 0)) (.atom (nuAtom 0))))) (.coeff (-1) (.atom (wSquare0 0)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem chkweightSquare00 : ok tweightSquare00=true ∧ decodedCheck 540973599882921212264795939754513005075299661860988438659031766043314076218086256101803270028960960404146580473095299767175523900930749990144551913946050126754187964414981206188781074100660675638296814498008256925847580971777599220570518424337445351925287506839283710296064 41 (num tweightSquare00) d42=true := by decide

theorem weightSquare00 {K : Type*} [Field K] [CharZero K] (g : K) (root : eval d42 g=0) :
    36*(x g 0)^0*(nu g 0)^2=(wSquare0 0).value g := by
  have e:=zero_of_check tweightSquare00 g root chkweightSquare00.1 chkweightSquare00.2
  change (((36:Int):K)*(((oneSmall).value g*((nuAtom 0).value g*(nuAtom 0).value g)))+((-1:Int):K)*((wSquare0 0).value g))=0 at e
  simp at e
  dsimp only [x,y,nu]
  linear_combination e

end RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo.Squared
