module

public import RKCert.ReviewedNative.SDIRK8FortyTwoCardinalData
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing SmallProjectiveCubicCut FirstFeedCircuit PackedCuts
open RKCert.Portable.SDIRK8DepthSevenRealDiagonals

private def G : Expr := .coeff carrierScale (.atom [0,1])
private def X : Expr := .atom (clockNum 1)
private def doubleClock : Expr := .minus (.coeff 2 X) G
private def dHead : Expr := .minus (.coeff 2 (.plus (.times G X) (.times (.minus X G) G))) (.times X X)
private def dSource : Expr := .times G G

set_option maxRecDepth 8192 in
private theorem c2check : equalCheck 33196124551047943668099262909529289208099569857939495199965258637525222491303265171197656391576830354305583092890406313459161208603294202463094998672911709496489454427212076189483008 doubleClock (.atom (clockNum 2))=true := by decide

set_option maxRecDepth 8192 in
private theorem d0check : equalCheck 13336028865759708548159703581442515594289516644631816320792515623528074475635264143042864401743108581485859821186866480891777603308238730160726712104661660092190315159028029116926156571823628049457930032271773203963381496074952922582327754752 dSource (.atom (defect0))=true := by decide

set_option maxRecDepth 8192 in
private theorem d1check : equalCheck 217327764647901735884376228537482684576559015509079127959763147156450094840678695795286273331320969476777252207261558135600619608691758879538488773484810059550172215990502245308525826306634891692269394568419570824204774972354079304853684576515249286092412155717123183761518144065105857969346366006994938535479442383180648843906646016 dHead (.atom (defect1))=true := by decide

theorem node0_read {K : Type*} [CommRing K] (g : K) :
    eval (clockNum 0) g=(carrierScale:K)*g := by
  change eval [0,carrierScale] g=_
  simp [eval,mul_comm]

theorem node2_read {K : Type*} [CommRing K] (g x : K) (p : (carrierScale:K)*x=eval (clockNum 1) g) :
    eval (clockNum 2) g=(carrierScale:K)*(2*x-g) := by
  have e:=eq_of_packed g c2check
  simp only [doubleClock,G,X,Packing.read,eval,mul_zero,add_zero,Int.cast_zero,Int.cast_one,mul_one,zero_add] at e
  rw [←e,←p]
  ring

theorem defects_read {K : Type*} [CommRing K] (g x : K) (p : (carrierScale:K)*x=eval (clockNum 1) g) :
    eval defect0 g=(carrierScale:K)^2*g^2 ∧
    eval defect1 g=(carrierScale:K)^2*(2*(g*x+(x-g)*g)-x^2) := by
  have e:=eq_of_packed g d0check
  have h:=eq_of_packed g d1check
  simp only [dSource,dHead,G,X,Packing.read,eval,mul_zero,add_zero,Int.cast_zero,Int.cast_one,mul_one,zero_add] at e h
  constructor
  · rw [←e];ring
  · rw [←h,←p];ring

def momentScale : ℤ := 74088000

private theorem mt0 : equalCheck 18446744073709551616 (.coeff (momentScale*carrierScale^0) (.atom (FivePrefix.momentCoeffs 0))) (.atom (shiftMoment 0))=true := by decide

private theorem mt1 : equalCheck 10576895500643977583230644928524336637254474927428499508554380724390492659780981533203027367035444557561459392400373732868096 (.coeff (momentScale*carrierScale^1) (.atom (FivePrefix.momentCoeffs 1))) (.atom (shiftMoment 1))=true := by decide

private theorem mt2 : equalCheck 24258095192198577111702804507226602425888844017448384549047688094157046135724638848919975137947601217976370792142673018846430938189293974866316988672518455300069609000325779774222895087993725700394734362401819824232700732090875904 (.coeff (momentScale*carrierScale^2) (.atom (FivePrefix.momentCoeffs 2))) (.atom (shiftMoment 2))=true := by decide

private theorem mt3 : equalCheck 27817953874931422193200157252797783625799553985162128378849682836025612139606873061796642986409084093027488282529479441356879309912545136580926563006055687622422043646784287399491305767249266136610482504757705065498211196461322151021271625793951908619828755931791767521474322440333549820076334848895352132541368625047123052020050690048 (.coeff (momentScale*carrierScale^3) (.atom (FivePrefix.momentCoeffs 3))) (.atom (shiftMoment 3))=true := by decide

private theorem mt4 : equalCheck 63800438711830863662958268760632305190527433078988594978137913176016743546939910090544946591007772916151498805985170324491799963546272847005040673899210925533934562709562846547645317899120460327206605478459348213530311947151760873612845206279080158573679095846730783406218050319441554812867452182919042887649910353898408807131321301736542870049228790110054803450789737866292840821284086512002449948340972793367707816069804143877966845181952 (.coeff (momentScale*carrierScale^4) (.atom (FivePrefix.momentCoeffs 4))) (.atom (shiftMoment 4))=true := by decide

theorem moments_read {K : Type*} [CommRing K] (g : K) (k : ℕ) :
    eval (shiftMoment k) g=(momentScale:K)*(carrierScale:K)^k*FivePrefix.M g k := by
  match k with
  | 0 => simpa only [Packing.read,Int.cast_mul,Int.cast_pow,FivePrefix.M] using (eq_of_packed g mt0).symm
  | 1 => simpa only [Packing.read,Int.cast_mul,Int.cast_pow,FivePrefix.M] using (eq_of_packed g mt1).symm
  | 2 => simpa only [Packing.read,Int.cast_mul,Int.cast_pow,FivePrefix.M] using (eq_of_packed g mt2).symm
  | 3 => simpa only [Packing.read,Int.cast_mul,Int.cast_pow,FivePrefix.M] using (eq_of_packed g mt3).symm
  | 4 => simpa only [Packing.read,Int.cast_mul,Int.cast_pow,FivePrefix.M] using (eq_of_packed g mt4).symm
  | k+5 => simp only [shiftMoment,FivePrefix.M,FivePrefix.momentCoeffs,eval,mul_zero]

end RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo
