module

public import RKCert.ReviewedNative.QuadraticPackedMomentForm

@[expose] public section

/-! Factor high powers before evaluating finite moments. A verified successor
step, not an untrusted table label, identifies the underlying physical power. -/
namespace RKResearch.Certified.QuadraticPackedRead
open scoped BigOperators
variable {I K : Type*} [Monoid K]

theorem powers_of_steps {n : ℕ} (C : ℕ→I→K) (c : I→K) (origin : ∀i,C 0 i=1)
    (step : ∀ j : Fin n,∀i,C (j.val+1) i=C j.val i*c i) :
    ∀k≤n,∀i,C k i=c i^k := by
  intro k hk i
  induction k with
  | zero=>rw [origin,pow_zero]
  | succ k ih=>rw [step ⟨k,by omega⟩ i,ih (by omega),pow_succ]

section Moment
variable {F : Type*} [Field F] [CharZero F]

theorem fixed_moment_val {n : ℕ} (L : Law) (c w p : Fin n→Form) (k : ℕ) (g z : F) (h : holds L g z)
    (power : ∀i,val (p i) g z=val (c i) g z^k) :
    val (massSum n (fun i=>prod L (w i) (p i))) g z=
      MarkedQuadrature.moment (fun i=>val (w i) g z) (fun i=>val (c i) g z) k := by
  rw [massSum_val]
  unfold MarkedQuadrature.moment
  apply Finset.sum_congr rfl
  intro i _
  rw [prod_val _ _ _ _ _ h,power]

end Moment
end RKResearch.Certified.QuadraticPackedRead
