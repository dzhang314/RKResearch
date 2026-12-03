module

public import RKCert.ReviewedNative.SDIRK8OneTwoQuinticData

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo.Squared
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing IntegerPolyRootReplay.RationalCircuit
open RKCert.Portable.SDIRK8DepthSevenRealDiagonals

private def tweightSquare01 : Term := .plus 119044157538324152781279901759883209260074192287886242329257530832843545408892524610277214444530160684625948006604166863638080679965360256333574493462739992699524957359659857943237261666286375519482011114687760908284145391712767166124322500 (.coeff (36) (.times (.atom (oneSmall)) (.times (.atom (nuAtom 1)) (.atom (nuAtom 1))))) (.coeff (-1) (.atom (wSquare0 1)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem chkweightSquare01 : ok tweightSquare01=true ∧ decodedCheck 3646154850295011369707131011438711095400799139943170490872585628683549034362552065955809589514611470241298944167703929337528884908857116141935206466329731088046102104871310118026124429524895811057809162863601918344981537942578416978660114536064864566618194697491810552574682390899399042017045361314411594716462268422176512674372084045971456 41 (num tweightSquare01) d42=true := by decide

theorem weightSquare01 {K : Type*} [Field K] [CharZero K] (g : K) (root : eval d42 g=0) :
    36*(x g 1)^0*(nu g 1)^2=(wSquare0 1).value g := by
  have e:=zero_of_check tweightSquare01 g root chkweightSquare01.1 chkweightSquare01.2
  change (((36:Int):K)*(((oneSmall).value g*((nuAtom 1).value g*(nuAtom 1).value g)))+((-1:Int):K)*((wSquare0 1).value g))=0 at e
  simp at e
  dsimp only [x,y,nu]
  linear_combination e

end RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo.Squared
