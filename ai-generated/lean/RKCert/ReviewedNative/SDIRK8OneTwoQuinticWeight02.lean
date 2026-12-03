module

public import RKCert.ReviewedNative.SDIRK8OneTwoQuinticData

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo.Squared
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing IntegerPolyRootReplay.RationalCircuit
open RKCert.Portable.SDIRK8DepthSevenRealDiagonals

private def tweightSquare02 : Term := .plus 648682823322641223923156740763309044170425114408053819360277192644667155768145105474264202621375517630138753225531971372552588561237676937118157923197863447565022870631273791589216567291139650935870440198258644190490000 (.coeff (36) (.times (.atom (oneSmall)) (.times (.atom (nuAtom 2)) (.atom (nuAtom 2))))) (.coeff (-1) (.atom (wSquare0 2)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem chkweightSquare02 : ok tweightSquare02=true ∧ decodedCheck 25300281663413827294061918339864663381194581220517764794612669753428792445999418361495047962679640561898384733039601488923726092173224184608376674992592313740189678034570795170558363467761652042654970959809093133570250935428086587327262919456144944542601257064044846194041676826903812816523290938580750782913463467636686848 41 (num tweightSquare02) d42=true := by decide

theorem weightSquare02 {K : Type*} [Field K] [CharZero K] (g : K) (root : eval d42 g=0) :
    36*(x g 2)^0*(nu g 2)^2=(wSquare0 2).value g := by
  have e:=zero_of_check tweightSquare02 g root chkweightSquare02.1 chkweightSquare02.2
  change (((36:Int):K)*(((oneSmall).value g*((nuAtom 2).value g*(nuAtom 2).value g)))+((-1:Int):K)*((wSquare0 2).value g))=0 at e
  simp at e
  dsimp only [x,y,nu]
  linear_combination e

end RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo.Squared
