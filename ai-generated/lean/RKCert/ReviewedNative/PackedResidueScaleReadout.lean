module

public import RKCert.ReviewedNative.PackedResidueProduct

@[expose] public section

namespace RKResearch.Certified.IntegerPolyRootReplay.PackedResidueProduct

/-- Transport one checked product of coefficient lists carrying external
integer scales. The remaining scale is local to this modular product.
Neither primitivity nor invertibility of the scales is needed. -/
theorem eval_scaled_product {K : Type*} [CommRing K] {x : K}
    {w : Nat} {P p q quotient r : ZP} (root : eval P x = 0)
    (a b k : Int)
    (packed : packedEq w P p q quotient (scale k r))
    (small : coefficientCost P p q quotient (scale k r) < 2^w) :
    eval (scale (a*b*k) r) x = eval (scale a p) x * eval (scale b q) x := by
  have h := remainder_sound root packed small
  rw [eval_scale] at h
  simp only [eval_scale, Int.cast_mul]
  calc
    _ = ((a : K)*(b : K)) * ((k : K)*eval r x) := by simp only [mul_assoc]
    _ = _ := by
      rw [h]
      ac_rfl

end RKResearch.Certified.IntegerPolyRootReplay.PackedResidueProduct
