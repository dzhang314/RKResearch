module

public import RKCert.ReviewedNative.SDIRK8SignedFiveCalibrationData

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo.Squared
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing IntegerPolyRootReplay.RationalCircuit
open RKCert.Portable.SDIRK8DepthSevenRealDiagonals

private def tgap14 : Term := .plus 637388887100505488993335004520978148474322863492661300100709357510033056917817674200361020447133080730688386947904420825760373803015872070000000000000000000000000000000000000000 (.times (.plus 2551163426717591699921978307979891127696801780000999027327322856508400000000000000000000000000000000000000 (.atom (yAtom 1)) (.coeff (-1) (.atom (yAtom 4)))) (.atom (diffinv14))) (.coeff (-1) (.atom (oneSmall)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem chkgap14 : ok tgap14=true ∧ decodedCheck 8452712498170643941637436558664265704301557216577944354047371344426782440907597751590676094202515006314790319892114058862117560952042968596008623655407033230534186943984081346699704282822823056848387726531379014466368452684024987821414350380272583623832617294363807973376 41 (num tgap14) d42=true := by decide

theorem gap14 {K : Type*} [Field K] [CharZero K] (g : K) (root : eval d42 g=0) :
    (yAtom 1).value g≠(yAtom 4).value g := by
  have e:=zero_of_check tgap14 g root chkgap14.1 chkgap14.2
  change ((((yAtom 1).value g+((-1:Int):K)*((yAtom 4).value g))*(diffinv14).value g)+((-1:Int):K)*((oneSmall).value g))=0 at e
  simp at e
  intro hz
  rw [hz] at e
  simp only [add_neg_cancel,zero_mul,zero_add,neg_eq_zero,one_ne_zero] at e

private def tgap23 : Term := .plus 254775918353399709416695693284344866874177950744847386458494068964088507675285582387004926057273521913123163413304555753943313578028000000000000000000000000000000000000000 (.times (.plus 2551163426717591699921978307979891127696801780000999027327322856508400000000000000000000000000000000000000 (.atom (yAtom 2)) (.coeff (-1) (.atom (yAtom 3)))) (.atom (diffinv23))) (.coeff (-1) (.atom (oneSmall)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem chkgap23 : ok tgap23=true ∧ decodedCheck 2063650512248692368563827284830142994214247367328599695812346519635444931862206482321942405811160890213571855442410658901884170154307365379884917884620857722298385484371113610034107490923540785363375909797699954703703235518560788042337487885808736236287260081631789056 41 (num tgap23) d42=true := by decide

theorem gap23 {K : Type*} [Field K] [CharZero K] (g : K) (root : eval d42 g=0) :
    (yAtom 2).value g≠(yAtom 3).value g := by
  have e:=zero_of_check tgap23 g root chkgap23.1 chkgap23.2
  change ((((yAtom 2).value g+((-1:Int):K)*((yAtom 3).value g))*(diffinv23).value g)+((-1:Int):K)*((oneSmall).value g))=0 at e
  simp at e
  intro hz
  rw [hz] at e
  simp only [add_neg_cancel,zero_mul,zero_add,neg_eq_zero,one_ne_zero] at e

end RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo.Squared
