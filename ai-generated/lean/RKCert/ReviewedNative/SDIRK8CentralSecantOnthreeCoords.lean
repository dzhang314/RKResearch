module

public import RKCert.ReviewedNative.SDIRK8CentralSecantOnthreeData
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.CentralSecant
open ThreeCoordinateKernel AffineCubicSecants CentralPower IntegerPolyRootReplay IntegerPolyRootReplay.Packing LostHead
variable {K : Type*} [Field K]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2200000 in
private theorem onThreePacked0 : equalCheck (2^95)
    (.plus (.plus (.plus (.plus (.plus (.plus (.times (.atom (f3 0)) (.times (.atom (L 3)) (.times (.atom (L 3)) (.times (.atom (L 3)) (.atom (L 3)))))) (.times (.times (.atom (f3 2)) (.times (.atom (L 3)) (.atom (L 3)))) (.minus (.atom []) (.times (.atom (L 0)) (.minus (.atom []) (.atom (L 2))))))) (.times (.atom (f3 3)) (.minus (.atom []) (.times (.atom (L 0)) (.minus (.times (.atom (L 3)) (.minus (.times (.atom (L 3)) (.minus (.atom []) (.atom (L 0)))) (.times (.atom (L 1)) (.minus (.atom []) (.atom (L 2)))))) (.times (.atom (L 2)) (.minus (.times (.atom (L 3)) (.minus (.atom []) (.atom (L 1)))) (.times (.atom (L 2)) (.minus (.atom []) (.atom (L 2))))))))))) (.times (.times (.atom (f3 5)) (.coeff (2) (.times (.atom (L 3)) (.times (.atom (L 3)) (.atom (L 3)))))) (.minus (.atom []) (.atom (L 0))))) (.times (.times (.atom (f3 6)) (.coeff (2) (.atom (L 3)))) (.minus (.atom []) (.times (.atom (L 0)) (.minus (.times (.atom (L 3)) (.minus (.atom []) (.atom (L 1)))) (.times (.atom (L 2)) (.minus (.atom []) (.atom (L 2))))))))) (.times (.times (.atom (f3 8)) (.coeff (4) (.times (.atom (L 3)) (.atom (L 3))))) (.minus (.atom []) (.times (.atom (L 0)) (.minus (.atom []) (.atom (L 2))))))) (.times (.times (.atom (f3 9)) (.coeff (8) (.times (.atom (L 3)) (.times (.atom (L 3)) (.atom (L 3)))))) (.minus (.atom []) (.atom (L 0)))))
    (.times (.coeff (-8) (.times (.times (.atom (gx)) (.atom (gx))) (.atom (L 3)))) (.atom (onThree0)))=true := by decide

theorem onThreePaid0 (g : K) : (onRow (lh g 0) (lh g 1) (lh g 2) (lh g 3) (values g f3)).a=(((-8:ℤ):K)*((g*g)*(lh g 3)))*(onThree g).a := by
  have e:=eq_of_packed g onThreePacked0
  change (onRow (lh g 0) (lh g 1) (lh g 2) (lh g 3) (values g f3)).a=(((-8:ℤ):K)*(((eval gx g)*(eval gx g))*(lh g 3)))*(onThree g).a at e
  simpa only [gx_value] using e

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2200000 in
private theorem onThreePacked1 : equalCheck (2^98)
    (.plus (.plus (.plus (.plus (.plus (.plus (.times (.times (.atom (f3 2)) (.times (.atom (L 3)) (.atom (L 3)))) (.minus (.times (.atom (L 3)) (.minus (.atom []) (.atom (L 0)))) (.times (.atom (L 1)) (.minus (.atom []) (.atom (L 2)))))) (.times (.atom (f3 3)) (.minus (.times (.atom (L 3)) (.minus (.atom []) (.times (.atom (L 0)) (.minus (.times (.atom (L 3)) (.minus (.atom []) (.atom (L 1)))) (.times (.atom (L 2)) (.minus (.atom []) (.atom (L 2)))))))) (.times (.atom (L 1)) (.minus (.times (.atom (L 3)) (.minus (.times (.atom (L 3)) (.minus (.atom []) (.atom (L 0)))) (.times (.atom (L 1)) (.minus (.atom []) (.atom (L 2)))))) (.times (.atom (L 2)) (.minus (.times (.atom (L 3)) (.minus (.atom []) (.atom (L 1)))) (.times (.atom (L 2)) (.minus (.atom []) (.atom (L 2))))))))))) (.times (.atom (f3 4)) (.coeff (2) (.times (.atom (L 3)) (.times (.atom (L 3)) (.times (.atom (L 3)) (.atom (L 3)))))))) (.times (.times (.atom (f3 5)) (.coeff (2) (.times (.atom (L 3)) (.times (.atom (L 3)) (.atom (L 3)))))) (.minus (.atom []) (.atom (L 1))))) (.times (.times (.atom (f3 6)) (.coeff (2) (.atom (L 3)))) (.minus (.times (.atom (L 3)) (.minus (.atom []) (.times (.atom (L 0)) (.minus (.atom []) (.atom (L 2)))))) (.times (.atom (L 1)) (.minus (.times (.atom (L 3)) (.minus (.atom []) (.atom (L 1)))) (.times (.atom (L 2)) (.minus (.atom []) (.atom (L 2))))))))) (.times (.times (.atom (f3 8)) (.coeff (4) (.times (.atom (L 3)) (.atom (L 3))))) (.minus (.times (.atom (L 3)) (.minus (.atom []) (.atom (L 0)))) (.times (.atom (L 1)) (.minus (.atom []) (.atom (L 2))))))) (.times (.times (.atom (f3 9)) (.coeff (8) (.times (.atom (L 3)) (.times (.atom (L 3)) (.atom (L 3)))))) (.minus (.atom []) (.atom (L 1)))))
    (.times (.coeff (-8) (.times (.times (.atom (gx)) (.atom (gx))) (.atom (L 3)))) (.atom (onThree1)))=true := by decide

theorem onThreePaid1 (g : K) : (onRow (lh g 0) (lh g 1) (lh g 2) (lh g 3) (values g f3)).b=(((-8:ℤ):K)*((g*g)*(lh g 3)))*(onThree g).b := by
  have e:=eq_of_packed g onThreePacked1
  change (onRow (lh g 0) (lh g 1) (lh g 2) (lh g 3) (values g f3)).b=(((-8:ℤ):K)*(((eval gx g)*(eval gx g))*(lh g 3)))*(onThree g).b at e
  simpa only [gx_value] using e

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2200000 in
private theorem onThreePacked2 : equalCheck (2^99)
    (.plus (.plus (.plus (.plus (.plus (.plus (.plus (.times (.atom (f3 1)) (.times (.atom (L 3)) (.times (.atom (L 3)) (.times (.atom (L 3)) (.atom (L 3)))))) (.times (.times (.atom (f3 2)) (.times (.atom (L 3)) (.atom (L 3)))) (.minus (.times (.atom (L 3)) (.minus (.atom []) (.atom (L 1)))) (.times (.atom (L 2)) (.minus (.atom []) (.atom (L 2))))))) (.times (.atom (f3 3)) (.minus (.times (.atom (L 3)) (.minus (.times (.atom (L 3)) (.minus (.atom []) (.times (.atom (L 0)) (.minus (.atom []) (.atom (L 2)))))) (.times (.atom (L 1)) (.minus (.times (.atom (L 3)) (.minus (.atom []) (.atom (L 1)))) (.times (.atom (L 2)) (.minus (.atom []) (.atom (L 2)))))))) (.times (.atom (L 2)) (.minus (.times (.atom (L 3)) (.minus (.times (.atom (L 3)) (.minus (.atom []) (.atom (L 0)))) (.times (.atom (L 1)) (.minus (.atom []) (.atom (L 2)))))) (.times (.atom (L 2)) (.minus (.times (.atom (L 3)) (.minus (.atom []) (.atom (L 1)))) (.times (.atom (L 2)) (.minus (.atom []) (.atom (L 2))))))))))) (.times (.times (.atom (f3 5)) (.coeff (2) (.times (.atom (L 3)) (.times (.atom (L 3)) (.atom (L 3)))))) (.minus (.atom []) (.atom (L 2))))) (.times (.times (.atom (f3 6)) (.coeff (2) (.atom (L 3)))) (.minus (.times (.atom (L 3)) (.minus (.times (.atom (L 3)) (.minus (.atom []) (.atom (L 0)))) (.times (.atom (L 1)) (.minus (.atom []) (.atom (L 2)))))) (.times (.atom (L 2)) (.minus (.times (.atom (L 3)) (.minus (.atom []) (.atom (L 1)))) (.times (.atom (L 2)) (.minus (.atom []) (.atom (L 2))))))))) (.times (.atom (f3 7)) (.coeff (4) (.times (.atom (L 3)) (.times (.atom (L 3)) (.times (.atom (L 3)) (.atom (L 3)))))))) (.times (.times (.atom (f3 8)) (.coeff (4) (.times (.atom (L 3)) (.atom (L 3))))) (.minus (.times (.atom (L 3)) (.minus (.atom []) (.atom (L 1)))) (.times (.atom (L 2)) (.minus (.atom []) (.atom (L 2))))))) (.times (.times (.atom (f3 9)) (.coeff (8) (.times (.atom (L 3)) (.times (.atom (L 3)) (.atom (L 3)))))) (.minus (.atom []) (.atom (L 2)))))
    (.times (.coeff (-8) (.times (.times (.atom (gx)) (.atom (gx))) (.atom (L 3)))) (.atom (onThree2)))=true := by decide

theorem onThreePaid2 (g : K) : (onRow (lh g 0) (lh g 1) (lh g 2) (lh g 3) (values g f3)).c=(((-8:ℤ):K)*((g*g)*(lh g 3)))*(onThree g).c := by
  have e:=eq_of_packed g onThreePacked2
  change (onRow (lh g 0) (lh g 1) (lh g 2) (lh g 3) (values g f3)).c=(((-8:ℤ):K)*(((eval gx g)*(eval gx g))*(lh g 3)))*(onThree g).c at e
  simpa only [gx_value] using e

theorem onThree_zero [CharZero K] (g x : K) (ng : g≠0) (nc : lh g 3≠0)
    (e : value3 (lh g 0) (lh g 1) (lh g 2) (lh g 3) x=0) (H : phi3 g (2*x) (x*x)=0) : aff (onThree g) x (x*x)=0 := by
  have raw:=on_reduction (lh g 0) (lh g 1) (lh g 2) (lh g 3) x (values g f3) e
  rw [model3,H,mul_zero] at raw
  exact divide_row raw (mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero ng ng) nc)) (onThreePaid0 g) (onThreePaid1 g) (onThreePaid2 g)

end RKResearch.Certified.Graded.DepthEight.CentralSecant
