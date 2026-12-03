module

public import RKCert.ReviewedNative.SDIRK8SignedFiveMassData

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo.Squared
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing IntegerPolyRootReplay.RationalCircuit
open RKCert.Portable.SDIRK8DepthSevenRealDiagonals

private def tcal0 : Term := .plus 85675893750427511073029487 (.plus 85675893750427511073029487 (.plus 85675893750427511073029487 (.plus 85675893750427511073029487 (.times (.atom (sumPoly 0)) (.plus 1 (.plus 1 (.coeff (280) (.atom (oneSmall))) (.coeff (-1680) (.atom (diagSmall)))) (.coeff (1680) (.times (.atom (diagSmall)) (.atom (diagSmall)))))) (.times (.atom (sumPoly 1)) (.plus 1 (.plus 1 (.coeff (210) (.atom (oneSmall))) (.coeff (-1120) (.atom (diagSmall)))) (.coeff (840) (.times (.atom (diagSmall)) (.atom (diagSmall))))))) (.times (.atom (sumPoly 2)) (.plus 1 (.plus 1 (.coeff (168) (.atom (oneSmall))) (.coeff (-840) (.atom (diagSmall)))) (.coeff (560) (.times (.atom (diagSmall)) (.atom (diagSmall))))))) (.times (.atom (sumPoly 3)) (.plus 1 (.plus 1 (.coeff (140) (.atom (oneSmall))) (.coeff (-672) (.atom (diagSmall)))) (.coeff (420) (.times (.atom (diagSmall)) (.atom (diagSmall))))))) (.coeff (-1) (.coeff (840) (.coeff (0) (.atom (oneSmall)))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem chkcal0 : ok tcal0=true ∧ decodedCheck 28269553036454149273332760011886696253239742350009903329945699220681916416 2 (num tcal0) d42=true := by decide

theorem cal0 {K : Type*} [Field K] [CharZero K] (g : K) (root : eval d42 g=0) :
    FiveSiteCardinal.fourRead (fun i=>(sumPoly i).value g) (J g)=0 := by
  have e:=zero_of_check tcal0 g root chkcal0.1 chkcal0.2
  change ((((((sumPoly 0).value g*((((280:Int):K)*((oneSmall).value g)+((-1680:Int):K)*((diagSmall).value g))+((1680:Int):K)*(((diagSmall).value g*(diagSmall).value g))))+((sumPoly 1).value g*((((210:Int):K)*((oneSmall).value g)+((-1120:Int):K)*((diagSmall).value g))+((840:Int):K)*(((diagSmall).value g*(diagSmall).value g)))))+((sumPoly 2).value g*((((168:Int):K)*((oneSmall).value g)+((-840:Int):K)*((diagSmall).value g))+((560:Int):K)*(((diagSmall).value g*(diagSmall).value g)))))+((sumPoly 3).value g*((((140:Int):K)*((oneSmall).value g)+((-672:Int):K)*((diagSmall).value g))+((420:Int):K)*(((diagSmall).value g*(diagSmall).value g)))))+((-1:Int):K)*(((840:Int):K)*(((0:Int):K)*((oneSmall).value g))))=0 at e
  simp at e
  norm_num [FiveSiteCardinal.fourRead,J]
  linear_combination (1/840:K)*e

private def tcal1 : Term := .plus 85675893750427511073029487 (.plus 85675893750427511073029487 (.plus 85675893750427511073029487 (.plus 85675893750427511073029487 (.times (.atom (sumPoly 0)) (.plus 1 (.plus 1 (.coeff (210) (.atom (oneSmall))) (.coeff (-1120) (.atom (diagSmall)))) (.coeff (840) (.times (.atom (diagSmall)) (.atom (diagSmall)))))) (.times (.atom (sumPoly 1)) (.plus 1 (.plus 1 (.coeff (168) (.atom (oneSmall))) (.coeff (-840) (.atom (diagSmall)))) (.coeff (560) (.times (.atom (diagSmall)) (.atom (diagSmall))))))) (.times (.atom (sumPoly 2)) (.plus 1 (.plus 1 (.coeff (140) (.atom (oneSmall))) (.coeff (-672) (.atom (diagSmall)))) (.coeff (420) (.times (.atom (diagSmall)) (.atom (diagSmall))))))) (.times (.atom (sumPoly 3)) (.plus 1 (.plus 1 (.coeff (120) (.atom (oneSmall))) (.coeff (-560) (.atom (diagSmall)))) (.coeff (336) (.times (.atom (diagSmall)) (.atom (diagSmall))))))) (.coeff (-1) (.coeff (840) (.atom (oneSmall))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem chkcal1 : ok tcal1=true ∧ decodedCheck 28269553036454149273332760011886696253239742350009903329945699220681916416 2 (num tcal1) d42=true := by decide

theorem cal1 {K : Type*} [Field K] [CharZero K] (g : K) (root : eval d42 g=0) :
    FiveSiteCardinal.fourRead (fun i=>(sumPoly i).value g) (fun i=>J g (i+1))=1 := by
  have e:=zero_of_check tcal1 g root chkcal1.1 chkcal1.2
  change ((((((sumPoly 0).value g*((((210:Int):K)*((oneSmall).value g)+((-1120:Int):K)*((diagSmall).value g))+((840:Int):K)*(((diagSmall).value g*(diagSmall).value g))))+((sumPoly 1).value g*((((168:Int):K)*((oneSmall).value g)+((-840:Int):K)*((diagSmall).value g))+((560:Int):K)*(((diagSmall).value g*(diagSmall).value g)))))+((sumPoly 2).value g*((((140:Int):K)*((oneSmall).value g)+((-672:Int):K)*((diagSmall).value g))+((420:Int):K)*(((diagSmall).value g*(diagSmall).value g)))))+((sumPoly 3).value g*((((120:Int):K)*((oneSmall).value g)+((-560:Int):K)*((diagSmall).value g))+((336:Int):K)*(((diagSmall).value g*(diagSmall).value g)))))+((-1:Int):K)*(((840:Int):K)*((oneSmall).value g)))=0 at e
  simp at e
  norm_num [FiveSiteCardinal.fourRead,J]
  linear_combination (1/840:K)*e

end RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo.Squared
