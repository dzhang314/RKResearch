module

public import RKCert.ReviewedNative.SDIRK8CentralSecantQuadtwoData
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.CentralSecant
open ThreeCoordinateKernel AffineCubicSecants CentralPower IntegerPolyRootReplay IntegerPolyRootReplay.Packing LostHead
variable {K : Type*} [Field K]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2200000 in
private theorem quadTwoPacked0 : equalCheck (2^113)
    (.plus (.plus (.plus (.plus (.plus (.plus (.plus (.plus (.times (.atom (f2 0)) (.times (.atom (L 2)) (.times (.atom (L 2)) (.times (.atom (L 2)) (.times (.atom (L 2)) (.atom (L 2))))))) (.times (.times (.atom (f2 1)) (.times (.atom (L 2)) (.times (.atom (L 2)) (.times (.atom (L 2)) (.atom (L 2)))))) (.minus (.atom []) (.atom (L 0))))) (.times (.times (.atom (f2 2)) (.times (.atom (L 2)) (.atom (L 2)))) (.minus (.atom []) (.times (.atom (L 0)) (.minus (.times (.atom (L 2)) (.minus (.atom []) (.atom (L 0)))) (.times (.atom (L 1)) (.minus (.atom []) (.atom (L 1))))))))) (.times (.atom (f2 3)) (.minus (.atom []) (.times (.atom (L 0)) (.minus (.times (.atom (L 2)) (.minus (.atom []) (.times (.atom (L 0)) (.minus (.times (.atom (L 2)) (.minus (.atom []) (.atom (L 0)))) (.times (.atom (L 1)) (.minus (.atom []) (.atom (L 1)))))))) (.times (.atom (L 1)) (.minus (.times (.atom (L 2)) (.minus (.atom []) (.times (.atom (L 0)) (.minus (.atom []) (.atom (L 1)))))) (.times (.atom (L 1)) (.minus (.times (.atom (L 2)) (.minus (.atom []) (.atom (L 0)))) (.times (.atom (L 1)) (.minus (.atom []) (.atom (L 1))))))))))))) (.times (.times (.atom (f2 5)) (.coeff (2) (.times (.atom (L 2)) (.times (.atom (L 2)) (.atom (L 2)))))) (.minus (.atom []) (.times (.atom (L 0)) (.minus (.atom []) (.atom (L 1))))))) (.times (.times (.atom (f2 6)) (.coeff (2) (.atom (L 2)))) (.minus (.atom []) (.times (.atom (L 0)) (.minus (.times (.atom (L 2)) (.minus (.atom []) (.times (.atom (L 0)) (.minus (.atom []) (.atom (L 1)))))) (.times (.atom (L 1)) (.minus (.times (.atom (L 2)) (.minus (.atom []) (.atom (L 0)))) (.times (.atom (L 1)) (.minus (.atom []) (.atom (L 1))))))))))) (.times (.times (.atom (f2 7)) (.coeff (4) (.times (.atom (L 2)) (.times (.atom (L 2)) (.times (.atom (L 2)) (.atom (L 2))))))) (.minus (.atom []) (.atom (L 0))))) (.times (.times (.atom (f2 8)) (.coeff (4) (.times (.atom (L 2)) (.atom (L 2))))) (.minus (.atom []) (.times (.atom (L 0)) (.minus (.times (.atom (L 2)) (.minus (.atom []) (.atom (L 0)))) (.times (.atom (L 1)) (.minus (.atom []) (.atom (L 1))))))))) (.times (.times (.atom (f2 9)) (.coeff (8) (.times (.atom (L 2)) (.times (.atom (L 2)) (.atom (L 2)))))) (.minus (.atom []) (.times (.atom (L 0)) (.minus (.atom []) (.atom (L 1)))))))
    (.atom (quadTwo0))=true := by decide

theorem quadTwoPaid0 (g : K) : (quadRow (lh g 0) (lh g 1) (lh g 2) (values g f2)).a=(quadTwo g).a := by
  have e:=eq_of_packed g quadTwoPacked0
  change (quadRow (lh g 0) (lh g 1) (lh g 2) (values g f2)).a=(quadTwo g).a at e
  exact e

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2200000 in
private theorem quadTwoPacked1 : equalCheck (2^116)
    (.plus (.plus (.plus (.plus (.plus (.plus (.plus (.plus (.times (.times (.atom (f2 1)) (.times (.atom (L 2)) (.times (.atom (L 2)) (.times (.atom (L 2)) (.atom (L 2)))))) (.minus (.atom []) (.atom (L 1)))) (.times (.times (.atom (f2 2)) (.times (.atom (L 2)) (.atom (L 2)))) (.minus (.times (.atom (L 2)) (.minus (.atom []) (.times (.atom (L 0)) (.minus (.atom []) (.atom (L 1)))))) (.times (.atom (L 1)) (.minus (.times (.atom (L 2)) (.minus (.atom []) (.atom (L 0)))) (.times (.atom (L 1)) (.minus (.atom []) (.atom (L 1))))))))) (.times (.atom (f2 3)) (.minus (.times (.atom (L 2)) (.minus (.atom []) (.times (.atom (L 0)) (.minus (.times (.atom (L 2)) (.minus (.atom []) (.times (.atom (L 0)) (.minus (.atom []) (.atom (L 1)))))) (.times (.atom (L 1)) (.minus (.times (.atom (L 2)) (.minus (.atom []) (.atom (L 0)))) (.times (.atom (L 1)) (.minus (.atom []) (.atom (L 1)))))))))) (.times (.atom (L 1)) (.minus (.times (.atom (L 2)) (.minus (.atom []) (.times (.atom (L 0)) (.minus (.times (.atom (L 2)) (.minus (.atom []) (.atom (L 0)))) (.times (.atom (L 1)) (.minus (.atom []) (.atom (L 1)))))))) (.times (.atom (L 1)) (.minus (.times (.atom (L 2)) (.minus (.atom []) (.times (.atom (L 0)) (.minus (.atom []) (.atom (L 1)))))) (.times (.atom (L 1)) (.minus (.times (.atom (L 2)) (.minus (.atom []) (.atom (L 0)))) (.times (.atom (L 1)) (.minus (.atom []) (.atom (L 1))))))))))))) (.times (.atom (f2 4)) (.coeff (2) (.times (.atom (L 2)) (.times (.atom (L 2)) (.times (.atom (L 2)) (.times (.atom (L 2)) (.atom (L 2))))))))) (.times (.times (.atom (f2 5)) (.coeff (2) (.times (.atom (L 2)) (.times (.atom (L 2)) (.atom (L 2)))))) (.minus (.times (.atom (L 2)) (.minus (.atom []) (.atom (L 0)))) (.times (.atom (L 1)) (.minus (.atom []) (.atom (L 1))))))) (.times (.times (.atom (f2 6)) (.coeff (2) (.atom (L 2)))) (.minus (.times (.atom (L 2)) (.minus (.atom []) (.times (.atom (L 0)) (.minus (.times (.atom (L 2)) (.minus (.atom []) (.atom (L 0)))) (.times (.atom (L 1)) (.minus (.atom []) (.atom (L 1)))))))) (.times (.atom (L 1)) (.minus (.times (.atom (L 2)) (.minus (.atom []) (.times (.atom (L 0)) (.minus (.atom []) (.atom (L 1)))))) (.times (.atom (L 1)) (.minus (.times (.atom (L 2)) (.minus (.atom []) (.atom (L 0)))) (.times (.atom (L 1)) (.minus (.atom []) (.atom (L 1))))))))))) (.times (.times (.atom (f2 7)) (.coeff (4) (.times (.atom (L 2)) (.times (.atom (L 2)) (.times (.atom (L 2)) (.atom (L 2))))))) (.minus (.atom []) (.atom (L 1))))) (.times (.times (.atom (f2 8)) (.coeff (4) (.times (.atom (L 2)) (.atom (L 2))))) (.minus (.times (.atom (L 2)) (.minus (.atom []) (.times (.atom (L 0)) (.minus (.atom []) (.atom (L 1)))))) (.times (.atom (L 1)) (.minus (.times (.atom (L 2)) (.minus (.atom []) (.atom (L 0)))) (.times (.atom (L 1)) (.minus (.atom []) (.atom (L 1))))))))) (.times (.times (.atom (f2 9)) (.coeff (8) (.times (.atom (L 2)) (.times (.atom (L 2)) (.atom (L 2)))))) (.minus (.times (.atom (L 2)) (.minus (.atom []) (.atom (L 0)))) (.times (.atom (L 1)) (.minus (.atom []) (.atom (L 1)))))))
    (.atom (quadTwo1))=true := by decide

theorem quadTwoPaid1 (g : K) : (quadRow (lh g 0) (lh g 1) (lh g 2) (values g f2)).b=(quadTwo g).b := by
  have e:=eq_of_packed g quadTwoPacked1
  change (quadRow (lh g 0) (lh g 1) (lh g 2) (values g f2)).b=(quadTwo g).b at e
  exact e

theorem quadTwo_zero (g x : K) (e : lh g 0+lh g 1*x+lh g 2*x^2=0) (H : phi2 g (2*x) (x*x)=0) :
    (quadTwo g).a+(quadTwo g).b*x=0 := by
  have z:=quad_reduction (lh g 0) (lh g 1) (lh g 2) x (values g f2) e
  rw [model2,H,mul_zero] at z
  simpa only [aff,quadTwoPaid0,quadTwoPaid1,mul_zero,add_zero] using z

end RKResearch.Certified.Graded.DepthEight.CentralSecant
