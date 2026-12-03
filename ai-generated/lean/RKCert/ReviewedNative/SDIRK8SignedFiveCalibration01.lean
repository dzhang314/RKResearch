module

public import RKCert.ReviewedNative.SDIRK8SignedFiveCalibrationData

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo.Squared
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing IntegerPolyRootReplay.RationalCircuit
open RKCert.Portable.SDIRK8DepthSevenRealDiagonals

private def tgap03 : Term := .plus 4039420265762928446580506213604731369302546531558410735319312212783448986837141316544249922136156852379395572485610000000000000000000000000000000000000000 (.times (.plus 2551163426717591699921978307979891127696801780000999027327322856508400000000000000000000000000000000000000 (.atom (yAtom 0)) (.coeff (-1) (.atom (yAtom 3)))) (.atom (diffinv03))) (.coeff (-1) (.atom (oneSmall)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem chkgap03 : ok tgap03=true ∧ decodedCheck 55935359215771408602380437370458668927190896820645805721565331449826296885454890936221258331688727295760467791443358828270306368666158938868056691487430819571314207632771898637239846213826130422353593766077627436476426862513159342998747631067332608 41 (num tgap03) d42=true := by decide

theorem gap03 {K : Type*} [Field K] [CharZero K] (g : K) (root : eval d42 g=0) :
    (yAtom 0).value g≠(yAtom 3).value g := by
  have e:=zero_of_check tgap03 g root chkgap03.1 chkgap03.2
  change ((((yAtom 0).value g+((-1:Int):K)*((yAtom 3).value g))*(diffinv03).value g)+((-1:Int):K)*((oneSmall).value g))=0 at e
  simp at e
  intro hz
  rw [hz] at e
  simp only [add_neg_cancel,zero_mul,zero_add,neg_eq_zero,one_ne_zero] at e

private def tgap04 : Term := .plus 1298487825874239027744983225077643770341795494968018166729369025582063890125471935599138718458115085520613025700890192023891930000000000000000000000000000000000000000 (.times (.plus 2551163426717591699921978307979891127696801780000999027327322856508400000000000000000000000000000000000000 (.atom (yAtom 0)) (.coeff (-1) (.atom (yAtom 4)))) (.atom (diffinv04))) (.coeff (-1) (.atom (oneSmall)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem chkgap04 : ok tgap04=true ∧ decodedCheck 3843848616348006517745232740100739512991620911897345810779084488070467360061046634469074021673129666994459657822569196861021537621146748550021867984199631441940340184366542119596353715143242451107829641173966144591017133590878523965063482310266674005030207488 41 (num tgap04) d42=true := by decide

theorem gap04 {K : Type*} [Field K] [CharZero K] (g : K) (root : eval d42 g=0) :
    (yAtom 0).value g≠(yAtom 4).value g := by
  have e:=zero_of_check tgap04 g root chkgap04.1 chkgap04.2
  change ((((yAtom 0).value g+((-1:Int):K)*((yAtom 4).value g))*(diffinv04).value g)+((-1:Int):K)*((oneSmall).value g))=0 at e
  simp at e
  intro hz
  rw [hz] at e
  simp only [add_neg_cancel,zero_mul,zero_add,neg_eq_zero,one_ne_zero] at e

end RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo.Squared
