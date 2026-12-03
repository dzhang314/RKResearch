module

public import RKCert.ReviewedNative.SDIRK8FourQ28LCorePage005

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.FourQ28LCore
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def opening (g z : K) : ℕ→Triple K
  | 0=>⟨val n_000 g z,val n_010 g z,val n_020 g z⟩
  | 1=>⟨val n_100 g z,val n_110 g z,val n_120 g z⟩
  | 2=>⟨val n_200 g z,val n_210 g z,val n_220 g z⟩
  | 3=>⟨val n_300 g z,val n_310 g z,val n_320 g z⟩
  | _=>⟨0,0,0⟩

def closing (g z : K) : ℕ→Triple K
  | 0=>⟨val n_001 g z,val n_011 g z,val n_021 g z⟩
  | 1=>⟨val n_101 g z,val n_111 g z,val n_121 g z⟩
  | 2=>⟨val n_201 g z,val n_211 g z,val n_221 g z⟩
  | 3=>⟨val n_301 g z,val n_311 g z,val n_321 g z⟩
  | _=>⟨0,0,0⟩

def UM (g z : K) : Triple K:=⟨val u0 g z,val u1 g z,val u2 g z⟩
def VM (g z : K) : Triple K:=⟨val v0 g z,val v1 g z,val v2 g z⟩

theorem original_minors (g z : K) (p : Point cs g z) (W : ℕ→Triple K) :
    let R:FourRows K:=⟨W,opening g z,closing g z⟩
    Bezout (coeffMinor R 2) (coeffMinor R 3) (UM g z) (VM g z) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · change s_bez0 g z=1
    simpa only [Int.cast_one,Int.cast_zero] using (h_bez0 g z p).symm.trans (int_val 1 g z)
  · change s_bez1 g z=0
    simpa only [Int.cast_one,Int.cast_zero] using (h_bez1 g z p).symm.trans (int_val 0 g z)
  · change s_bez2 g z=0
    simpa only [Int.cast_one,Int.cast_zero] using (h_bez2 g z p).symm.trans (int_val 0 g z)
  · change s_bez3 g z=0
    simpa only [Int.cast_one,Int.cast_zero] using (h_bez3 g z p).symm.trans (int_val 0 g z)
  · change s_bez4 g z=0
    simpa only [Int.cast_one,Int.cast_zero] using (h_bez4 g z p).symm.trans (int_val 0 g z)
  · change s_bez5 g z=0
    simpa only [Int.cast_one,Int.cast_zero] using (h_bez5 g z p).symm.trans (int_val 0 g z)

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.FourQ28LCore
