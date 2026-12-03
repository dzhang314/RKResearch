module

public import RKCert.ReviewedNative.QuadraticPackedFiniteRead
public import RKCert.ReviewedNative.MarkedMomentRecovery

@[expose] public section

/-! Compare finite moments over the full quadratic algebra to their actual
specializations. The counts are the number of physical sites and the order
of the test; no individual coefficient needs to be a unit. -/
namespace RKResearch.Certified.QuadraticPackedRead
open IntegerPolyRootReplay

def momentForm {n : ℕ} (L : Law) (c w : Fin n→Form) (k : ℕ) : Form:=
  massSum n (fun i=>prod L (w i) (powAt L (c i) k))

variable {K : Type*} [Field K] [CharZero K]

theorem momentForm_val {n : ℕ} (L : Law) (c w : Fin n→Form) (k : ℕ) (g z : K) (h : holds L g z) :
    val (momentForm L c w k) g z=MarkedQuadrature.moment (fun i=>val (w i) g z) (fun i=>val (c i) g z) k := by
  simp only [momentForm,massSum_val,prod_val _ _ _ _ _ h,powAt_val _ _ _ _ _ h,MarkedQuadrature.moment]

end RKResearch.Certified.QuadraticPackedRead
