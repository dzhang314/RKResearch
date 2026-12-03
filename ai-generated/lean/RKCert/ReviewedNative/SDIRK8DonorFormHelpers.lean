module

public import RKCert.ReviewedNative.SDIRK8DonorGateChart

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart
open QuadraticPackedRead IntegerPolyRootReplay

def pw (L : Law) (x : Form) (n : ℕ) : Form:=
  match n with
  | 2=>prod L x x
  | 3=>prod L (prod L x x) x
  | 4=>prod L (prod L x x) (prod L x x)
  | _=>castP [1]

theorem pw_val {K : Type*} [Field K] [CharZero K] (L : Law) (x : Form) (n : ℕ) (g z : K)
    (h : holds L g z) (k : n=2 ∨ n=3 ∨ n=4 := by decide) : val (pw L x n) g z=val x g z^n := by
  rcases k with rfl|rfl|rfl <;> simp only [pw,prod_val _ _ _ _ _ h] <;> ring

theorem int_val {K : Type*} [Field K] (a : ℤ) (g z : K) : val (castP [a]) g z=(a:K):=by
  simp [castP_val,eval]

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart
