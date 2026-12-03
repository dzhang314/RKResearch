module

public import RKCert.ReviewedNative.SDIRK8BlindBez28Page005

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindBez28
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

open SexticDonorBezout

def A (g z : K) : ℕ→K
  | 0=>val a0 g z
  | 1=>val a1 g z
  | 2=>val a2 g z
  | 3=>val a3 g z
  | 4=>val a4 g z
  | 5=>val a5 g z
  | 6=>val a6 g z
  | _=>0

def B (g z : K) : ℕ→K
  | 0=>val b0 g z
  | 1=>val b1 g z
  | 2=>val b2 g z
  | 3=>val b3 g z
  | 4=>val b4 g z
  | 5=>val b5 g z
  | 6=>val b6 g z
  | _=>0

def L (g z : K) : ℕ→K
  | 0=>val l0 g z
  | 1=>val l1 g z
  | 2=>val l2 g z
  | 3=>val l3 g z
  | 4=>val l4 g z
  | 5=>val l5 g z
  | _=>0

def R (g z : K) : ℕ→K
  | 0=>val r0 g z
  | 1=>val r1 g z
  | 2=>val r2 g z
  | 3=>val r3 g z
  | 4=>val r4 g z
  | 5=>val r5 g z
  | _=>0

theorem original_certificate (g z : K) (p : Point cs g z) :
    SexticDonorBezout.Certificate (A g z) (B g z) (L g z) (R g z) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change s_bez0 g z=1
    exact (h_bez0 g z p).symm.trans (one_atom g z)
  · change s_bez1 g z=0
    exact (h_bez1 g z p).symm.trans (zero_atom g z)
  · change s_bez2 g z=0
    exact (h_bez2 g z p).symm.trans (zero_atom g z)
  · change s_bez3 g z=0
    exact (h_bez3 g z p).symm.trans (zero_atom g z)
  · change s_bez4 g z=0
    exact (h_bez4 g z p).symm.trans (zero_atom g z)
  · change s_bez5 g z=0
    exact (h_bez5 g z p).symm.trans (zero_atom g z)
  · change s_bez6 g z=0
    exact (h_bez6 g z p).symm.trans (zero_atom g z)
  · change s_bez7 g z=0
    exact (h_bez7 g z p).symm.trans (zero_atom g z)
  · change s_bez8 g z=0
    exact (h_bez8 g z p).symm.trans (zero_atom g z)
  · change s_bez9 g z=0
    exact (h_bez9 g z p).symm.trans (zero_atom g z)
  · change s_bez10 g z=0
    exact (h_bez10 g z p).symm.trans (zero_atom g z)
  · change s_bez11 g z=0
    exact (h_bez11 g z p).symm.trans (zero_atom g z)

theorem no_shared_root (g z : K) (p : Point cs g z) (t : K)
    (ha : sextic (A g z) t=0) (hb : sextic (B g z) t=0) : False :=
  SexticDonorBezout.no_common _ _ _ _ (original_certificate g z p) t ha hb

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindBez28
