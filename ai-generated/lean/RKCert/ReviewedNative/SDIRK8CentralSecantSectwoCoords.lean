module

public import RKCert.ReviewedNative.SDIRK8CentralSecantSectwoData
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.CentralSecant
open ThreeCoordinateKernel AffineCubicSecants CentralPower IntegerPolyRootReplay IntegerPolyRootReplay.Packing LostHead
variable {K : Type*} [Field K]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2200000 in
private theorem secTwoPacked0 : equalCheck (2^55)
    (.plus (.plus (.plus (.plus (.plus (.times (.atom (f2 0)) (.times (.atom (L 3)) (.atom (L 3)))) (.times (.atom (f2 3)) (.times (.atom (L 0)) (.atom (L 0))))) (.times (.times (.atom (f2 5)) (.atom (L 3))) (.atom (L 0)))) (.times (.times (.atom (f2 7)) (.atom (L 3))) (.minus (.atom []) (.atom (L 1))))) (.times (.atom (f2 8)) (.times (.atom (L 0)) (.minus (.atom []) (.atom (L 2)))))) (.times (.atom (f2 9)) (.plus (.minus (.atom []) (.times (.atom (L 1)) (.minus (.atom []) (.atom (L 2))))) (.times (.atom (L 0)) (.atom (L 3))))))
    (.times (.coeff (16) (.times (.atom (gx)) (.atom (gx)))) (.atom (secTwo0)))=true := by decide

theorem secTwoPaid0 (g : K) : (secRow (lh g 0) (lh g 1) (lh g 2) (lh g 3) (values g f2)).a=(((16:ℤ):K)*(g*g))*(secTwo g).a := by
  have e:=eq_of_packed g secTwoPacked0
  change (secRow (lh g 0) (lh g 1) (lh g 2) (lh g 3) (values g f2)).a=(((16:ℤ):K)*((eval gx g)*(eval gx g)))*(secTwo g).a at e
  simpa only [gx_value] using e

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2200000 in
private theorem secTwoPacked1 : equalCheck (2^56)
    (.plus (.plus (.plus (.plus (.plus (.plus (.times (.times (.atom (f2 2)) (.atom (L 3))) (.atom (L 0))) (.times (.atom (f2 3)) (.times (.atom (L 0)) (.atom (L 1))))) (.times (.atom (f2 4)) (.times (.atom (L 3)) (.atom (L 3))))) (.times (.atom (f2 6)) (.times (.atom (L 0)) (.minus (.atom []) (.atom (L 2)))))) (.times (.times (.atom (f2 7)) (.atom (L 3))) (.minus (.atom []) (.atom (L 2))))) (.times (.atom (f2 8)) (.times (.atom (L 0)) (.atom (L 3))))) (.times (.atom (f2 9)) (.minus (.times (.atom (L 3)) (.minus (.atom []) (.atom (L 1)))) (.times (.atom (L 2)) (.minus (.atom []) (.atom (L 2)))))))
    (.times (.coeff (16) (.times (.atom (gx)) (.atom (gx)))) (.atom (secTwo1)))=true := by decide

theorem secTwoPaid1 (g : K) : (secRow (lh g 0) (lh g 1) (lh g 2) (lh g 3) (values g f2)).b=(((16:ℤ):K)*(g*g))*(secTwo g).b := by
  have e:=eq_of_packed g secTwoPacked1
  change (secRow (lh g 0) (lh g 1) (lh g 2) (lh g 3) (values g f2)).b=(((16:ℤ):K)*((eval gx g)*(eval gx g)))*(secTwo g).b at e
  simpa only [gx_value] using e

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2200000 in
private theorem secTwoPacked2 : equalCheck (2^59)
    (.plus (.plus (.plus (.plus (.plus (.plus (.plus (.times (.atom (f2 1)) (.times (.atom (L 3)) (.atom (L 3)))) (.times (.times (.atom (f2 2)) (.atom (L 3))) (.atom (L 1)))) (.times (.atom (f2 3)) (.plus (.minus (.atom []) (.times (.atom (L 2)) (.atom (L 0)))) (.times (.atom (L 1)) (.atom (L 1)))))) (.times (.times (.atom (f2 5)) (.atom (L 3))) (.minus (.atom []) (.atom (L 2))))) (.times (.atom (f2 6)) (.plus (.times (.atom (L 3)) (.atom (L 0))) (.times (.atom (L 1)) (.minus (.atom []) (.atom (L 2))))))) (.times (.times (.atom (f2 7)) (.atom (L 3))) (.atom (L 3)))) (.times (.atom (f2 8)) (.plus (.minus (.times (.atom (L 3)) (.minus (.atom []) (.atom (L 1)))) (.times (.atom (L 2)) (.minus (.atom []) (.atom (L 2))))) (.times (.atom (L 1)) (.atom (L 3)))))) (.times (.atom (f2 9)) (.minus (.times (.atom (L 3)) (.minus (.atom []) (.atom (L 2)))) (.times (.atom (L 2)) (.atom (L 3))))))
    (.times (.coeff (16) (.times (.atom (gx)) (.atom (gx)))) (.atom (secTwo2)))=true := by decide

theorem secTwoPaid2 (g : K) : (secRow (lh g 0) (lh g 1) (lh g 2) (lh g 3) (values g f2)).c=(((16:ℤ):K)*(g*g))*(secTwo g).c := by
  have e:=eq_of_packed g secTwoPacked2
  change (secRow (lh g 0) (lh g 1) (lh g 2) (lh g 3) (values g f2)).c=(((16:ℤ):K)*((eval gx g)*(eval gx g)))*(secTwo g).c at e
  simpa only [gx_value] using e

theorem secTwo_zero [CharZero K] (g s p : K) (ng : g≠0)
    (e : Secant (lh g 0) (lh g 1) (lh g 2) (lh g 3) s p) (H : phi2 g s p=0) : aff (secTwo g) s p=0 := by
  have raw:=sec_reduction (lh g 0) (lh g 1) (lh g 2) (lh g 3) s p (values g f2) e
  rw [model2,H,mul_zero] at raw
  exact divide_row raw (mul_ne_zero (by norm_num) (mul_ne_zero ng ng)) (secTwoPaid0 g) (secTwoPaid1 g) (secTwoPaid2 g)

end RKResearch.Certified.Graded.DepthEight.CentralSecant
