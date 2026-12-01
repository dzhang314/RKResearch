module

public import RKCert.ReviewedNative.SDIRK8PhysicalWordDefs

@[expose] public section

namespace RKResearch.Certified.Graded.SDIRKEightDepth
open RKResearch SDIRKSix ScalarWordMoments
open scoped Matrix
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}

theorem no_common_LM (g : K) (z : L g = 0) : M g ≠ 0 := by
  intro h
  have identity : (-1715+48104*g-430416*g^2+1501920*g^3-1940400*g^4+665280*g^5) * L g + (1716-72072*g+1032976*g^2-6346368*g^3+17115840*g^4-18184320*g^5+5322240*g^6) * M g = (1:K) := by
    unfold L M
    ring
  rw [z,h] at identity
  norm_num at identity

theorem no_common_LP (g : K) (z : L g = 0) : P g ≠ 0 := by
  intro h
  have identity : (181426994+784194712*g-28693981008*g^2+79469957280*g^3-28892367840*g^4) * L g + (-22588435+223250349*g+4432380750*g^2-62743327500*g^3+231290010000*g^4-281748423600*g^5+86677103520*g^6) * P g = (719514:K) := by
    unfold L P
    ring
  rw [z,h] at identity
  norm_num at identity


end RKResearch.Certified.Graded.SDIRKEightDepth
