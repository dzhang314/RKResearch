module

public import RKCert.ReviewedNative.SDIRK8SignedFiveCalibrationData

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo.Squared
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing IntegerPolyRootReplay.RationalCircuit
open RKCert.Portable.SDIRK8DepthSevenRealDiagonals

private def tgap01 : Term := .plus 139532783688838146707016364550432332982479713591647642343034395083782525852897494222238946815020000000000000000000000000000000000000000 (.times (.plus 2551163426717591699921978307979891127696801780000999027327322856508400000000000000000000000000000000000000 (.atom (yAtom 0)) (.coeff (-1) (.atom (yAtom 1)))) (.atom (diffinv01))) (.coeff (-1) (.atom (oneSmall)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem chkgap01 : ok tgap01=true ∧ decodedCheck 1516130949512411069481425281701662651618052751090524034315480505884815383482789928057498446121725076123523174508917063677901933636830873429144811792032403456254350562520361235888930942999607856274670897650113739014543795755679744 41 (num tgap01) d42=true := by decide

theorem gap01 {K : Type*} [Field K] [CharZero K] (g : K) (root : eval d42 g=0) :
    (yAtom 0).value g≠(yAtom 1).value g := by
  have e:=zero_of_check tgap01 g root chkgap01.1 chkgap01.2
  change ((((yAtom 0).value g+((-1:Int):K)*((yAtom 1).value g))*(diffinv01).value g)+((-1:Int):K)*((oneSmall).value g))=0 at e
  simp at e
  intro hz
  rw [hz] at e
  simp only [add_neg_cancel,zero_mul,zero_add,neg_eq_zero,one_ne_zero] at e

private def tgap02 : Term := .plus 279065567377676293414032729100864665964959427183295284686068790167565051705794988444477893630040000000000000000000000000000000000000000 (.times (.plus 2551163426717591699921978307979891127696801780000999027327322856508400000000000000000000000000000000000000 (.atom (yAtom 0)) (.coeff (-1) (.atom (yAtom 2)))) (.atom (diffinv02))) (.coeff (-1) (.atom (oneSmall)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem chkgap02 : ok tgap02=true ∧ decodedCheck 3032261899024822138962850563403325303236105502181048068630961011769630766965579856114996892243450152247046349017834127355803867273661746858289623584064806912508701125040722471777861885999215712549341795300227478029087591511359488 41 (num tgap02) d42=true := by decide

theorem gap02 {K : Type*} [Field K] [CharZero K] (g : K) (root : eval d42 g=0) :
    (yAtom 0).value g≠(yAtom 2).value g := by
  have e:=zero_of_check tgap02 g root chkgap02.1 chkgap02.2
  change ((((yAtom 0).value g+((-1:Int):K)*((yAtom 2).value g))*(diffinv02).value g)+((-1:Int):K)*((oneSmall).value g))=0 at e
  simp at e
  intro hz
  rw [hz] at e
  simp only [add_neg_cancel,zero_mul,zero_add,neg_eq_zero,one_ne_zero] at e

end RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo.Squared
