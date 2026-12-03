module

public import RKCert.ReviewedNative.SDIRK8CentralSecantLeadingReduction
public import RKCert.ReviewedNative.SDIRK8CentralSecantModel2
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.CentralSecant
open ThreeCoordinateKernel AffineCubicSecants CentralPower IntegerPolyRootReplay IntegerPolyRootReplay.Packing LostHead
def absdropU : ZP := [442238901425936,-67589156583902464,4687878896651823936,-195708649119549748224,5497742967175721724672,-109969679314061442355200,1614395788873271561009664,-17622357002109155105424384,142554733058228717677731840,-830230291572314782817525760,3154249705266084219218436096,-4464711410585384474473144320,-31127117692861671334018744320,263167297890036135882906009600,-1081887285285630217608147763200,2930316673412051733202456412160,-5542377075437784691563469209600,7354906181697963752259688857600,-6707363670077301756936585216000,4029824322422941812771520512000,-1486568008632959984710818201600,297164366965537370252771328000,-23884293799052075128061952000]
def absdropV : ZP := [6909982824787,-268342530157380,3567286462836600,-20756058394851024,54103871904040224,-56435580370184400,16396960415834880]
variable {K : Type*} [Field K]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2200000 in
private theorem absdropIdentity : equalCheck (2^130)
    (.plus (.times (.atom (absdropU)) (.atom (L 3))) (.times (.atom (absdropV)) (.plus (.plus (.plus (.plus (.plus (.plus (.plus (.plus (.plus (.times (.atom (f2 0)) (.times (.atom (L 2)) (.times (.atom (L 2)) (.atom (L 2))))) (.times (.times (.atom (f2 1)) (.atom (L 0))) (.times (.atom (L 2)) (.atom (L 2))))) (.times (.times (.atom (f2 2)) (.times (.atom (L 0)) (.atom (L 0)))) (.atom (L 2)))) (.times (.atom (f2 3)) (.times (.atom (L 0)) (.times (.atom (L 0)) (.atom (L 0)))))) (.times (.times (.atom (f2 4)) (.minus (.atom []) (.atom (L 1)))) (.times (.atom (L 2)) (.atom (L 2))))) (.times (.times (.times (.atom (f2 5)) (.minus (.atom []) (.atom (L 1)))) (.atom (L 0))) (.atom (L 2)))) (.times (.times (.atom (f2 6)) (.minus (.atom []) (.atom (L 1)))) (.times (.atom (L 0)) (.atom (L 0))))) (.times (.times (.atom (f2 7)) (.times (.minus (.atom []) (.atom (L 1))) (.minus (.atom []) (.atom (L 1))))) (.atom (L 2)))) (.times (.times (.atom (f2 8)) (.times (.minus (.atom []) (.atom (L 1))) (.minus (.atom []) (.atom (L 1))))) (.atom (L 0)))) (.times (.atom (f2 9)) (.times (.minus (.atom []) (.atom (L 1))) (.times (.minus (.atom []) (.atom (L 1))) (.minus (.atom []) (.atom (L 1)))))))))
    (.atom [639568])=true := by decide

theorem absdrop_impossible [CharZero K] (g : K)
    (l : lh g 3=0) (r : dropForm (lh g 0) (lh g 1) (lh g 2) (values g f2)=0) : False := by
  have e:=eq_of_packed g absdropIdentity
  change eval absdropU g*(lh g 3)+eval absdropV g*(dropForm (lh g 0) (lh g 1) (lh g 2) (values g f2))=eval [639568] g at e
  rw [l,r,mul_zero,mul_zero,add_zero,integer_value] at e
  exact (by norm_num : ((639568:ℤ):K)≠0) e.symm

end RKResearch.Certified.Graded.DepthEight.CentralSecant
