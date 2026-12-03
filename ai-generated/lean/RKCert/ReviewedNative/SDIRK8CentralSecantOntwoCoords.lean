module

public import RKCert.ReviewedNative.SDIRK8CentralSecantOntwoData
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.CentralSecant
open ThreeCoordinateKernel AffineCubicSecants CentralPower IntegerPolyRootReplay IntegerPolyRootReplay.Packing LostHead
variable {K : Type*} [Field K]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2200000 in
private theorem onTwoPacked0 : equalCheck (2^95)
    (.plus (.plus (.plus (.plus (.plus (.plus (.times (.atom (f2 0)) (.times (.atom (L 3)) (.times (.atom (L 3)) (.times (.atom (L 3)) (.atom (L 3)))))) (.times (.times (.atom (f2 2)) (.times (.atom (L 3)) (.atom (L 3)))) (.minus (.atom []) (.times (.atom (L 0)) (.minus (.atom []) (.atom (L 2))))))) (.times (.atom (f2 3)) (.minus (.atom []) (.times (.atom (L 0)) (.minus (.times (.atom (L 3)) (.minus (.times (.atom (L 3)) (.minus (.atom []) (.atom (L 0)))) (.times (.atom (L 1)) (.minus (.atom []) (.atom (L 2)))))) (.times (.atom (L 2)) (.minus (.times (.atom (L 3)) (.minus (.atom []) (.atom (L 1)))) (.times (.atom (L 2)) (.minus (.atom []) (.atom (L 2))))))))))) (.times (.times (.atom (f2 5)) (.coeff (2) (.times (.atom (L 3)) (.times (.atom (L 3)) (.atom (L 3)))))) (.minus (.atom []) (.atom (L 0))))) (.times (.times (.atom (f2 6)) (.coeff (2) (.atom (L 3)))) (.minus (.atom []) (.times (.atom (L 0)) (.minus (.times (.atom (L 3)) (.minus (.atom []) (.atom (L 1)))) (.times (.atom (L 2)) (.minus (.atom []) (.atom (L 2))))))))) (.times (.times (.atom (f2 8)) (.coeff (4) (.times (.atom (L 3)) (.atom (L 3))))) (.minus (.atom []) (.times (.atom (L 0)) (.minus (.atom []) (.atom (L 2))))))) (.times (.times (.atom (f2 9)) (.coeff (8) (.times (.atom (L 3)) (.times (.atom (L 3)) (.atom (L 3)))))) (.minus (.atom []) (.atom (L 0)))))
    (.times (.coeff (16) (.times (.atom (gx)) (.atom (gx)))) (.atom (onTwo0)))=true := by decide

theorem onTwoPaid0 (g : K) : (onRow (lh g 0) (lh g 1) (lh g 2) (lh g 3) (values g f2)).a=(((16:ℤ):K)*(g*g))*(onTwo g).a := by
  have e:=eq_of_packed g onTwoPacked0
  change (onRow (lh g 0) (lh g 1) (lh g 2) (lh g 3) (values g f2)).a=(((16:ℤ):K)*((eval gx g)*(eval gx g)))*(onTwo g).a at e
  simpa only [gx_value] using e

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2200000 in
private theorem onTwoPacked1 : equalCheck (2^97)
    (.plus (.plus (.plus (.plus (.plus (.plus (.times (.times (.atom (f2 2)) (.times (.atom (L 3)) (.atom (L 3)))) (.minus (.times (.atom (L 3)) (.minus (.atom []) (.atom (L 0)))) (.times (.atom (L 1)) (.minus (.atom []) (.atom (L 2)))))) (.times (.atom (f2 3)) (.minus (.times (.atom (L 3)) (.minus (.atom []) (.times (.atom (L 0)) (.minus (.times (.atom (L 3)) (.minus (.atom []) (.atom (L 1)))) (.times (.atom (L 2)) (.minus (.atom []) (.atom (L 2)))))))) (.times (.atom (L 1)) (.minus (.times (.atom (L 3)) (.minus (.times (.atom (L 3)) (.minus (.atom []) (.atom (L 0)))) (.times (.atom (L 1)) (.minus (.atom []) (.atom (L 2)))))) (.times (.atom (L 2)) (.minus (.times (.atom (L 3)) (.minus (.atom []) (.atom (L 1)))) (.times (.atom (L 2)) (.minus (.atom []) (.atom (L 2))))))))))) (.times (.atom (f2 4)) (.coeff (2) (.times (.atom (L 3)) (.times (.atom (L 3)) (.times (.atom (L 3)) (.atom (L 3)))))))) (.times (.times (.atom (f2 5)) (.coeff (2) (.times (.atom (L 3)) (.times (.atom (L 3)) (.atom (L 3)))))) (.minus (.atom []) (.atom (L 1))))) (.times (.times (.atom (f2 6)) (.coeff (2) (.atom (L 3)))) (.minus (.times (.atom (L 3)) (.minus (.atom []) (.times (.atom (L 0)) (.minus (.atom []) (.atom (L 2)))))) (.times (.atom (L 1)) (.minus (.times (.atom (L 3)) (.minus (.atom []) (.atom (L 1)))) (.times (.atom (L 2)) (.minus (.atom []) (.atom (L 2))))))))) (.times (.times (.atom (f2 8)) (.coeff (4) (.times (.atom (L 3)) (.atom (L 3))))) (.minus (.times (.atom (L 3)) (.minus (.atom []) (.atom (L 0)))) (.times (.atom (L 1)) (.minus (.atom []) (.atom (L 2))))))) (.times (.times (.atom (f2 9)) (.coeff (8) (.times (.atom (L 3)) (.times (.atom (L 3)) (.atom (L 3)))))) (.minus (.atom []) (.atom (L 1)))))
    (.times (.coeff (16) (.times (.atom (gx)) (.atom (gx)))) (.atom (onTwo1)))=true := by decide

theorem onTwoPaid1 (g : K) : (onRow (lh g 0) (lh g 1) (lh g 2) (lh g 3) (values g f2)).b=(((16:ℤ):K)*(g*g))*(onTwo g).b := by
  have e:=eq_of_packed g onTwoPacked1
  change (onRow (lh g 0) (lh g 1) (lh g 2) (lh g 3) (values g f2)).b=(((16:ℤ):K)*((eval gx g)*(eval gx g)))*(onTwo g).b at e
  simpa only [gx_value] using e

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2200000 in
private theorem onTwoPacked2 : equalCheck (2^99)
    (.plus (.plus (.plus (.plus (.plus (.plus (.plus (.times (.atom (f2 1)) (.times (.atom (L 3)) (.times (.atom (L 3)) (.times (.atom (L 3)) (.atom (L 3)))))) (.times (.times (.atom (f2 2)) (.times (.atom (L 3)) (.atom (L 3)))) (.minus (.times (.atom (L 3)) (.minus (.atom []) (.atom (L 1)))) (.times (.atom (L 2)) (.minus (.atom []) (.atom (L 2))))))) (.times (.atom (f2 3)) (.minus (.times (.atom (L 3)) (.minus (.times (.atom (L 3)) (.minus (.atom []) (.times (.atom (L 0)) (.minus (.atom []) (.atom (L 2)))))) (.times (.atom (L 1)) (.minus (.times (.atom (L 3)) (.minus (.atom []) (.atom (L 1)))) (.times (.atom (L 2)) (.minus (.atom []) (.atom (L 2)))))))) (.times (.atom (L 2)) (.minus (.times (.atom (L 3)) (.minus (.times (.atom (L 3)) (.minus (.atom []) (.atom (L 0)))) (.times (.atom (L 1)) (.minus (.atom []) (.atom (L 2)))))) (.times (.atom (L 2)) (.minus (.times (.atom (L 3)) (.minus (.atom []) (.atom (L 1)))) (.times (.atom (L 2)) (.minus (.atom []) (.atom (L 2))))))))))) (.times (.times (.atom (f2 5)) (.coeff (2) (.times (.atom (L 3)) (.times (.atom (L 3)) (.atom (L 3)))))) (.minus (.atom []) (.atom (L 2))))) (.times (.times (.atom (f2 6)) (.coeff (2) (.atom (L 3)))) (.minus (.times (.atom (L 3)) (.minus (.times (.atom (L 3)) (.minus (.atom []) (.atom (L 0)))) (.times (.atom (L 1)) (.minus (.atom []) (.atom (L 2)))))) (.times (.atom (L 2)) (.minus (.times (.atom (L 3)) (.minus (.atom []) (.atom (L 1)))) (.times (.atom (L 2)) (.minus (.atom []) (.atom (L 2))))))))) (.times (.atom (f2 7)) (.coeff (4) (.times (.atom (L 3)) (.times (.atom (L 3)) (.times (.atom (L 3)) (.atom (L 3)))))))) (.times (.times (.atom (f2 8)) (.coeff (4) (.times (.atom (L 3)) (.atom (L 3))))) (.minus (.times (.atom (L 3)) (.minus (.atom []) (.atom (L 1)))) (.times (.atom (L 2)) (.minus (.atom []) (.atom (L 2))))))) (.times (.times (.atom (f2 9)) (.coeff (8) (.times (.atom (L 3)) (.times (.atom (L 3)) (.atom (L 3)))))) (.minus (.atom []) (.atom (L 2)))))
    (.times (.coeff (16) (.times (.atom (gx)) (.atom (gx)))) (.atom (onTwo2)))=true := by decide

theorem onTwoPaid2 (g : K) : (onRow (lh g 0) (lh g 1) (lh g 2) (lh g 3) (values g f2)).c=(((16:ℤ):K)*(g*g))*(onTwo g).c := by
  have e:=eq_of_packed g onTwoPacked2
  change (onRow (lh g 0) (lh g 1) (lh g 2) (lh g 3) (values g f2)).c=(((16:ℤ):K)*((eval gx g)*(eval gx g)))*(onTwo g).c at e
  simpa only [gx_value] using e

theorem onTwo_zero [CharZero K] (g x : K) (ng : g≠0)
    (e : value3 (lh g 0) (lh g 1) (lh g 2) (lh g 3) x=0) (H : phi2 g (2*x) (x*x)=0) : aff (onTwo g) x (x*x)=0 := by
  have raw:=on_reduction (lh g 0) (lh g 1) (lh g 2) (lh g 3) x (values g f2) e
  rw [model2,H,mul_zero] at raw
  exact divide_row raw (mul_ne_zero (by norm_num) (mul_ne_zero ng ng)) (onTwoPaid0 g) (onTwoPaid1 g) (onTwoPaid2 g)

end RKResearch.Certified.Graded.DepthEight.CentralSecant
