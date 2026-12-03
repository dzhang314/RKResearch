module

public import RKCert.ReviewedNative.SDIRK8CentralSecantSecthreeData
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.CentralSecant
open ThreeCoordinateKernel AffineCubicSecants CentralPower IntegerPolyRootReplay IntegerPolyRootReplay.Packing LostHead
variable {K : Type*} [Field K]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2200000 in
private theorem secThreePacked0 : equalCheck (2^55)
    (.plus (.plus (.plus (.plus (.plus (.times (.atom (f3 0)) (.times (.atom (L 3)) (.atom (L 3)))) (.times (.atom (f3 3)) (.times (.atom (L 0)) (.atom (L 0))))) (.times (.times (.atom (f3 5)) (.atom (L 3))) (.atom (L 0)))) (.times (.times (.atom (f3 7)) (.atom (L 3))) (.minus (.atom []) (.atom (L 1))))) (.times (.atom (f3 8)) (.times (.atom (L 0)) (.minus (.atom []) (.atom (L 2)))))) (.times (.atom (f3 9)) (.plus (.minus (.atom []) (.times (.atom (L 1)) (.minus (.atom []) (.atom (L 2))))) (.times (.atom (L 0)) (.atom (L 3))))))
    (.times (.coeff (-8) (.times (.times (.atom (gx)) (.atom (gx))) (.atom (L 3)))) (.atom (secThree0)))=true := by decide

theorem secThreePaid0 (g : K) : (secRow (lh g 0) (lh g 1) (lh g 2) (lh g 3) (values g f3)).a=(((-8:ℤ):K)*((g*g)*(lh g 3)))*(secThree g).a := by
  have e:=eq_of_packed g secThreePacked0
  change (secRow (lh g 0) (lh g 1) (lh g 2) (lh g 3) (values g f3)).a=(((-8:ℤ):K)*(((eval gx g)*(eval gx g))*(lh g 3)))*(secThree g).a at e
  simpa only [gx_value] using e

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2200000 in
private theorem secThreePacked1 : equalCheck (2^57)
    (.plus (.plus (.plus (.plus (.plus (.plus (.times (.times (.atom (f3 2)) (.atom (L 3))) (.atom (L 0))) (.times (.atom (f3 3)) (.times (.atom (L 0)) (.atom (L 1))))) (.times (.atom (f3 4)) (.times (.atom (L 3)) (.atom (L 3))))) (.times (.atom (f3 6)) (.times (.atom (L 0)) (.minus (.atom []) (.atom (L 2)))))) (.times (.times (.atom (f3 7)) (.atom (L 3))) (.minus (.atom []) (.atom (L 2))))) (.times (.atom (f3 8)) (.times (.atom (L 0)) (.atom (L 3))))) (.times (.atom (f3 9)) (.minus (.times (.atom (L 3)) (.minus (.atom []) (.atom (L 1)))) (.times (.atom (L 2)) (.minus (.atom []) (.atom (L 2)))))))
    (.times (.coeff (-8) (.times (.times (.atom (gx)) (.atom (gx))) (.atom (L 3)))) (.atom (secThree1)))=true := by decide

theorem secThreePaid1 (g : K) : (secRow (lh g 0) (lh g 1) (lh g 2) (lh g 3) (values g f3)).b=(((-8:ℤ):K)*((g*g)*(lh g 3)))*(secThree g).b := by
  have e:=eq_of_packed g secThreePacked1
  change (secRow (lh g 0) (lh g 1) (lh g 2) (lh g 3) (values g f3)).b=(((-8:ℤ):K)*(((eval gx g)*(eval gx g))*(lh g 3)))*(secThree g).b at e
  simpa only [gx_value] using e

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2200000 in
private theorem secThreePacked2 : equalCheck (2^59)
    (.plus (.plus (.plus (.plus (.plus (.plus (.plus (.times (.atom (f3 1)) (.times (.atom (L 3)) (.atom (L 3)))) (.times (.times (.atom (f3 2)) (.atom (L 3))) (.atom (L 1)))) (.times (.atom (f3 3)) (.plus (.minus (.atom []) (.times (.atom (L 2)) (.atom (L 0)))) (.times (.atom (L 1)) (.atom (L 1)))))) (.times (.times (.atom (f3 5)) (.atom (L 3))) (.minus (.atom []) (.atom (L 2))))) (.times (.atom (f3 6)) (.plus (.times (.atom (L 3)) (.atom (L 0))) (.times (.atom (L 1)) (.minus (.atom []) (.atom (L 2))))))) (.times (.times (.atom (f3 7)) (.atom (L 3))) (.atom (L 3)))) (.times (.atom (f3 8)) (.plus (.minus (.times (.atom (L 3)) (.minus (.atom []) (.atom (L 1)))) (.times (.atom (L 2)) (.minus (.atom []) (.atom (L 2))))) (.times (.atom (L 1)) (.atom (L 3)))))) (.times (.atom (f3 9)) (.minus (.times (.atom (L 3)) (.minus (.atom []) (.atom (L 2)))) (.times (.atom (L 2)) (.atom (L 3))))))
    (.times (.coeff (-8) (.times (.times (.atom (gx)) (.atom (gx))) (.atom (L 3)))) (.atom (secThree2)))=true := by decide

theorem secThreePaid2 (g : K) : (secRow (lh g 0) (lh g 1) (lh g 2) (lh g 3) (values g f3)).c=(((-8:ℤ):K)*((g*g)*(lh g 3)))*(secThree g).c := by
  have e:=eq_of_packed g secThreePacked2
  change (secRow (lh g 0) (lh g 1) (lh g 2) (lh g 3) (values g f3)).c=(((-8:ℤ):K)*(((eval gx g)*(eval gx g))*(lh g 3)))*(secThree g).c at e
  simpa only [gx_value] using e

theorem secThree_zero [CharZero K] (g s p : K) (ng : g≠0) (nc : lh g 3≠0)
    (e : Secant (lh g 0) (lh g 1) (lh g 2) (lh g 3) s p) (H : phi3 g s p=0) : aff (secThree g) s p=0 := by
  have raw:=sec_reduction (lh g 0) (lh g 1) (lh g 2) (lh g 3) s p (values g f3) e
  rw [model3,H,mul_zero] at raw
  exact divide_row raw (mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero ng ng) nc)) (secThreePaid0 g) (secThreePaid1 g) (secThreePaid2 g)

end RKResearch.Certified.Graded.DepthEight.CentralSecant
