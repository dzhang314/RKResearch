module

public import RKCert.ReviewedNative.SDIRK8SignedFiveMassData

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo.Squared
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing IntegerPolyRootReplay.RationalCircuit
open RKCert.Portable.SDIRK8DepthSevenRealDiagonals

private def tcal2 : Term := .plus 3084332175015390398629061532 (.plus 85675893750427511073029487 (.plus 85675893750427511073029487 (.plus 85675893750427511073029487 (.times (.atom (sumPoly 0)) (.plus 1 (.plus 1 (.coeff (168) (.atom (oneSmall))) (.coeff (-840) (.atom (diagSmall)))) (.coeff (560) (.times (.atom (diagSmall)) (.atom (diagSmall)))))) (.times (.atom (sumPoly 1)) (.plus 1 (.plus 1 (.coeff (140) (.atom (oneSmall))) (.coeff (-672) (.atom (diagSmall)))) (.coeff (420) (.times (.atom (diagSmall)) (.atom (diagSmall))))))) (.times (.atom (sumPoly 2)) (.plus 1 (.plus 1 (.coeff (120) (.atom (oneSmall))) (.coeff (-560) (.atom (diagSmall)))) (.coeff (336) (.times (.atom (diagSmall)) (.atom (diagSmall))))))) (.times (.atom (sumPoly 3)) (.plus 1 (.plus 1 (.coeff (105) (.atom (oneSmall))) (.coeff (-480) (.atom (diagSmall)))) (.coeff (280) (.times (.atom (diagSmall)) (.atom (diagSmall))))))) (.coeff (-1) (.coeff (840) (.atom (sumA))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem chkcal2 : ok tcal2=true ∧ decodedCheck 904625697166532776746648320380374280103671755200316906558262375061821325312 2 (num tcal2) d42=true := by decide

theorem cal2 {K : Type*} [Field K] [CharZero K] (g : K) (root : eval d42 g=0) :
    FiveSiteCardinal.fourRead (fun i=>(sumPoly i).value g) (fun i=>J g (i+2))=sumA.value g := by
  have e:=zero_of_check tcal2 g root chkcal2.1 chkcal2.2
  change ((((((sumPoly 0).value g*((((168:Int):K)*((oneSmall).value g)+((-840:Int):K)*((diagSmall).value g))+((560:Int):K)*(((diagSmall).value g*(diagSmall).value g))))+((sumPoly 1).value g*((((140:Int):K)*((oneSmall).value g)+((-672:Int):K)*((diagSmall).value g))+((420:Int):K)*(((diagSmall).value g*(diagSmall).value g)))))+((sumPoly 2).value g*((((120:Int):K)*((oneSmall).value g)+((-560:Int):K)*((diagSmall).value g))+((336:Int):K)*(((diagSmall).value g*(diagSmall).value g)))))+((sumPoly 3).value g*((((105:Int):K)*((oneSmall).value g)+((-480:Int):K)*((diagSmall).value g))+((280:Int):K)*(((diagSmall).value g*(diagSmall).value g)))))+((-1:Int):K)*(((840:Int):K)*((sumA).value g)))=0 at e
  simp at e
  norm_num [FiveSiteCardinal.fourRead,J]
  linear_combination (1/840:K)*e

private def tbasis0 : Term := .plus 8094726195336420402994746748677578068990550597563299160043289244273595910384117272902136426636386113298404235667187633945924893278740799614201105196033771018312310438987409689779151205658689329759452061347185745695872170969114939993042887842313225260822802860720204393905856789791178880000 (.coeff (840) (.plus 8094726195336420402994746748677578068990550597563299160043289244273595910384117272902136426636386113298404235667187633945924893278740799614201105196033771018312310438987409689779151205658689329759452061347185745695872170969114939993042887842313225260822802860720204393905856789791178880000 (.plus 8094726195336420402994746748677578068990550597563299160043289244273595910384117272902136426636386113298404235667187633945924893278740799614201105196033771018312310438987409689779151205658689329759452061347185745695872170969114939993042887842313225260822802860720204393905856789791178880000 (.plus 878332766602696893222128348633794035337249480611984722682497219163383982898474348170096594550852533877545988234520462801639374128350383144446639256697421218732255525137324533914953375788281692935920561456150913165581707726444715300753469840191547609668389450049626057808930693760000 (.plus 3776112607110563994207807459959847536201690475660833832902712929782311295841789509523946178666661649386693203503075725954358260773116685028402401273984823190062759944362629818777546901490553619889793920000 (.times (.atom (biasMass 0)) (.atom (oneSmall))) (.times (.atom (biasMass 1)) (.atom (oneSmall)))) (.times (.atom (biasMass 2)) (.atom (oneSmall)))) (.times (.atom (biasMass 3)) (.atom (oneSmall)))) (.times (.atom (biasMass 4)) (.atom (oneSmall))))) (.coeff (-1) (.plus 18250486242694617743367228 (.plus 1 (.plus 1 (.coeff (168) (.atom (oneSmall))) (.coeff (-840) (.atom (diagSmall)))) (.coeff (560) (.times (.atom (diagSmall)) (.atom (diagSmall))))) (.coeff (-1) (.times (.atom (sumA)) (.plus 1 (.plus 1 (.coeff (210) (.atom (oneSmall))) (.coeff (-1120) (.atom (diagSmall)))) (.coeff (840) (.times (.atom (diagSmall)) (.atom (diagSmall)))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem chkbasis0 : ok tbasis0=true ∧ decodedCheck 1823077425147505684853565505719355547700399569971585245436292814341774517181276032977904794757305735120649472083851964668764442454428558070967603233164865544023051052435655059013062214762447905528904581431800959172490768971289208489330057268032432283309097348745905276287341195449699521008522680657205797358231134211088256337186042022985728 2 (num tbasis0) d42=true := by decide

theorem basis0 {K : Type*} [Field K] [CharZero K] (g : K) (root : eval d42 g=0) :
    FiveSiteCardinal.moment (fun i=>(biasMass i).value g) (fun i=>1-y g i) 0=J g (0+2)-sumA.value g*J g (0+1) := by
  have e:=zero_of_check tbasis0 g root chkbasis0.1 chkbasis0.2
  change (((840:Int):K)*(((((((biasMass 0).value g*(oneSmall).value g)+((biasMass 1).value g*(oneSmall).value g))+((biasMass 2).value g*(oneSmall).value g))+((biasMass 3).value g*(oneSmall).value g))+((biasMass 4).value g*(oneSmall).value g)))+((-1:Int):K)*((((((168:Int):K)*((oneSmall).value g)+((-840:Int):K)*((diagSmall).value g))+((560:Int):K)*(((diagSmall).value g*(diagSmall).value g)))+((-1:Int):K)*(((sumA).value g*((((210:Int):K)*((oneSmall).value g)+((-1120:Int):K)*((diagSmall).value g))+((840:Int):K)*(((diagSmall).value g*(diagSmall).value g))))))))=0 at e
  simp at e
  norm_num [FiveSiteCardinal.moment,Fin.sum_univ_succ,y,J]
  linear_combination (1/840:K)*e

end RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo.Squared
