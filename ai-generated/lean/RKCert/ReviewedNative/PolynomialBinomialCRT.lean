module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Algebra.Polynomial.Degree.Domain
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.Ring

@[expose] public section

/-! Exact equality by a collection of short monic binomial
quotients. Neither irreducibility nor separability is used.
This is a degree argument with full quotient identities, not
an inference from a finite set of scalar evaluations. -/
namespace RKResearch.Certified.PolynomialBinomialCRT
open Polynomial
open scoped BigOperators
noncomputable section

variable {K : Type*} [Field K]

def binomial (k : Nat) (a : K) : K[X] := X^k-C a

theorem binomial_coprime (k : Nat) {a b : K} (different : a≠b) :
    IsCoprime (binomial k a) (binomial k b) := by
  refine ⟨C ((b-a)⁻¹),-C ((b-a)⁻¹),?_⟩
  calc
    _=C ((b-a)⁻¹)*(C b-C a):=by unfold binomial;ring
    _=C ((b-a)⁻¹*(b-a)):=by rw [map_mul,map_sub]
    _=1:=by rw [inv_mul_cancel₀ (sub_ne_zero.mpr different.symm),map_one]

theorem binomial_product_dvd (s : Finset K) (k : Nat) (F : K[X])
    (each : ∀a∈s,binomial k a∣F) :
    (∏ a∈s,binomial k a)∣F := by
  apply Finset.prod_dvd_of_coprime
  · intro a ha b hb different
    exact binomial_coprime k different
  · exact each

theorem binomial_product_degree (s : Finset K) (k : Nat) (hk : k≠0) :
    (∏ a∈s,binomial k a).natDegree=s.card*k := by
  have h (a : K) (_ : a∈s) : (binomial k a).Monic := monic_X_pow_sub_C a hk
  rw [natDegree_prod_of_monic s (binomial k) h]
  simp [binomial,natDegree_X_pow_sub_C,nsmul_eq_mul]

theorem eq_of_binomial_dvd (s : Finset K) (k : Nat) (hk : k≠0) (P Q : K[X])
    (bound : max P.natDegree Q.natDegree<s.card*k)
    (each : ∀a∈s,binomial k a∣P-Q) : P=Q := by
  by_contra ne
  have h : (∏ a∈s,binomial k a)∣P-Q := binomial_product_dvd s k (P-Q) each
  have e:=natDegree_le_of_dvd h (sub_ne_zero.mpr ne)
  rw [binomial_product_degree s k hk] at e
  exact (not_le_of_gt bound) (e.trans (natDegree_sub_le P Q))

/-- The number of paid coefficients is the sum of quotient degrees.
The same statement works even when a fixed binomial has repeated
or reducible factors. -/
theorem eq_of_binomial_quotient (s : Finset K) (k : Nat) (hk : k≠0) (P Q : K[X])
    (bound : max P.natDegree Q.natDegree<s.card*k)
    (each : ∀a∈s,AdjoinRoot.mk (binomial k a) P=AdjoinRoot.mk (binomial k a) Q) :
    P=Q := by
  apply eq_of_binomial_dvd s k hk P Q bound
  intro a ha
  simpa only [AdjoinRoot.mk_eq_mk] using each a ha

end
end RKResearch.Certified.PolynomialBinomialCRT
