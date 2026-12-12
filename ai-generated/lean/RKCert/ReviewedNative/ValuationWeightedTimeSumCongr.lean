module

public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-! A weighted triangular coefficient sum is extensional in
its narrow input bank. No model, dependent coefficient casts,
or actual moment data is present in this proof. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open scoped BigOperators

theorem i38_weighted_time_sum_congr {R : Type*} [CommRing R] {a b : ℕ}
    (s : R) (W : Fin a→Fin b→R) (P Q : Fin b→ℕ→R) (j : ℕ)
    (fit : ∀k n,n≤j→P k n=Q k n) :
    (∑ r : Fin a,if r.val≤j then s^r.val*(∑ k : Fin b,W r k*P k (j-r.val)) else 0)=
      ∑ r : Fin a,if r.val≤j then s^r.val*(∑ k : Fin b,W r k*Q k (j-r.val)) else 0 := by
  apply Finset.sum_congr rfl
  intro r _
  by_cases h : r.val≤j
  · simp only [h,if_true]
    have e : (∑ k : Fin b,W r k*P k (j-r.val))=∑ k : Fin b,W r k*Q k (j-r.val) :=
      Finset.sum_congr rfl (fun k _=>congrArg (fun x=> W r k*x) (fit k _ (Nat.sub_le _ _)))
    rw [e]
  · simp only [h,if_false]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
