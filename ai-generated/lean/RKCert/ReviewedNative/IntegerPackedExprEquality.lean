module

public import RKCert.ReviewedNative.IntegerPolyPacking

@[expose] public section
/-! A packed equality of two integer polynomial circuits, uniform in the
target commutative ring. No physical diagonal is reduced modulo a prime. -/
namespace RKResearch.Certified.IntegerPolyRootReplay.Packing

def equalCheck (B : ℕ) (p q : Expr) : Bool :=
  decide (read (B:ℤ) p=read (B:ℤ) q) && decide (bound p+bound q<B)

theorem eq_of_packed {R : Type*} [CommRing R] (g : R) {B : ℕ} {p q : Expr}
    (checked : equalCheck B p q=true) : read g p=read g q := by
  have checks := Bool.and_eq_true_iff.mp checked
  have raw : read (B:ℤ) p=read (B:ℤ) q := of_decide_eq_true checks.1
  have small : bound p+bound q<B := of_decide_eq_true checks.2
  have n := Nat.le_trans (norm_sub (data p) (data q)) (Nat.add_le_add (data_bound p) (data_bound q))
  have e : eval (sub (data p) (data q)) (B:ℤ)=0 := by rw [eval_sub,data_eval,data_eval,raw,sub_self]
  have z := eval_zero_at_all_of_packed (Nat.lt_of_le_of_lt n small) e g
  rwa [eval_sub,data_eval,data_eval,sub_eq_zero] at z

end RKResearch.Certified.IntegerPolyRootReplay.Packing
