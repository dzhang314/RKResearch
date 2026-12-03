module

public import RKCert.ReviewedNative.SDIRK8SignedFiveCalibrationData

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo.Squared
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing IntegerPolyRootReplay.RationalCircuit
open RKCert.Portable.SDIRK8DepthSevenRealDiagonals

private def tgap24 : Term := .plus 157408046993508000929551548393805497810885838353832831727799390041130349823372997059276435676818775808109141057616965707759942414866000000000000000000000000000000000000000 (.times (.plus 2551163426717591699921978307979891127696801780000999027327322856508400000000000000000000000000000000000000 (.atom (yAtom 2)) (.coeff (-1) (.atom (yAtom 4)))) (.atom (diffinv24))) (.coeff (-1) (.atom (oneSmall)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem chkgap24 : ok tgap24=true ∧ decodedCheck 32244539253885818258809801325470984284597615114509370247067914369303827060346976286280350090799388909587060241287666545341940158661052584060701841947200901910912273193298650156782929545680324771302748590589061792245363054977512313161523248215761503691988438775496704 41 (num tgap24) d42=true := by decide

theorem gap24 {K : Type*} [Field K] [CharZero K] (g : K) (root : eval d42 g=0) :
    (yAtom 2).value g≠(yAtom 4).value g := by
  have e:=zero_of_check tgap24 g root chkgap24.1 chkgap24.2
  change ((((yAtom 2).value g+((-1:Int):K)*((yAtom 4).value g))*(diffinv24).value g)+((-1:Int):K)*((oneSmall).value g))=0 at e
  simp at e
  intro hz
  rw [hz] at e
  simp only [add_neg_cancel,zero_mul,zero_add,neg_eq_zero,one_ne_zero] at e

private def tgap34 : Term := .plus 10256870064639150131131022674159294873561873982225284683087454140968033545002421360251404111653179205050000000000000000000000000000000000000000 (.times (.plus 2551163426717591699921978307979891127696801780000999027327322856508400000000000000000000000000000000000000 (.atom (yAtom 3)) (.coeff (-1) (.atom (yAtom 4)))) (.atom (diffinv34))) (.coeff (-1) (.atom (oneSmall)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem chkgap34 : ok tgap34=true ∧ decodedCheck 203491651394038521547847039511757134922630564035519658215217828728150550470508791245160894801988351157926327837934364027279321339542216951915385621714197694277806322617004838820284371518304871360136871830318804992117027222823378335301632 41 (num tgap34) d42=true := by decide

theorem gap34 {K : Type*} [Field K] [CharZero K] (g : K) (root : eval d42 g=0) :
    (yAtom 3).value g≠(yAtom 4).value g := by
  have e:=zero_of_check tgap34 g root chkgap34.1 chkgap34.2
  change ((((yAtom 3).value g+((-1:Int):K)*((yAtom 4).value g))*(diffinv34).value g)+((-1:Int):K)*((oneSmall).value g))=0 at e
  simp at e
  intro hz
  rw [hz] at e
  simp only [add_neg_cancel,zero_mul,zero_add,neg_eq_zero,one_ne_zero] at e

end RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo.Squared
