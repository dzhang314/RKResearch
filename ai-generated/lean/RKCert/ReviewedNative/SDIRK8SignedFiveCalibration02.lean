module

public import RKCert.ReviewedNative.SDIRK8SignedFiveCalibrationData

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo.Squared
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing IntegerPolyRootReplay.RationalCircuit
open RKCert.Portable.SDIRK8DepthSevenRealDiagonals

private def tgap12 : Term := .plus 139532783688838146707016364550432332982479713591647642343034395083782525852897494222238946815020000000000000000000000000000000000000000 (.times (.plus 2551163426717591699921978307979891127696801780000999027327322856508400000000000000000000000000000000000000 (.atom (yAtom 1)) (.coeff (-1) (.atom (yAtom 2)))) (.atom (diffinv12))) (.coeff (-1) (.atom (oneSmall)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem chkgap12 : ok tgap12=true ∧ decodedCheck 6064523798049644277925701126806650606472211004362096137261922023539261533931159712229993784486900304494092698035668254711607734547323493716579247168129613825017402250081444943555723771998431425098683590600454956058175183022718976 41 (num tgap12) d42=true := by decide

theorem gap12 {K : Type*} [Field K] [CharZero K] (g : K) (root : eval d42 g=0) :
    (yAtom 1).value g≠(yAtom 2).value g := by
  have e:=zero_of_check tgap12 g root chkgap12.1 chkgap12.2
  change ((((yAtom 1).value g+((-1:Int):K)*((yAtom 2).value g))*(diffinv12).value g)+((-1:Int):K)*((oneSmall).value g))=0 at e
  simp at e
  intro hz
  rw [hz] at e
  simp only [add_neg_cancel,zero_mul,zero_add,neg_eq_zero,one_ne_zero] at e

private def tgap13 : Term := .plus 1420585614251473848876597362889802943140347492769083309506771249119008198547855686113372922121208718766335547903179146151450220558066842000000000000000000000000000000000000000 (.times (.plus 2551163426717591699921978307979891127696801780000999027327322856508400000000000000000000000000000000000000 (.atom (yAtom 1)) (.coeff (-1) (.atom (yAtom 3)))) (.atom (diffinv13))) (.coeff (-1) (.atom (oneSmall)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem chkgap13 : ok tgap13=true ∧ decodedCheck 132073632783916311588084946229129151629711831509030380531990177256668475639181214868604313971914296973668598748314282169720586889875671384312634744615734894227096670999751271042182879419106610263256058227052797101037007073187890434709599224691759119122384645224434499584 41 (num tgap13) d42=true := by decide

theorem gap13 {K : Type*} [Field K] [CharZero K] (g : K) (root : eval d42 g=0) :
    (yAtom 1).value g≠(yAtom 3).value g := by
  have e:=zero_of_check tgap13 g root chkgap13.1 chkgap13.2
  change ((((yAtom 1).value g+((-1:Int):K)*((yAtom 3).value g))*(diffinv13).value g)+((-1:Int):K)*((oneSmall).value g))=0 at e
  simp at e
  intro hz
  rw [hz] at e
  simp only [add_neg_cancel,zero_mul,zero_add,neg_eq_zero,one_ne_zero] at e

end RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo.Squared
