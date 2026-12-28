module

public import RKCert.ReviewedNative.Chronological.SquareCircuitChebyshev
public import RKCert.ReviewedNative.Chronological.SquareCircuitPhysical

@[expose] public section

/-! The local square circuit from a split pencil. The site choice and
root splitting are the only remaining geometric hypotheses. -/
namespace RKResearch.Certified.Graded.SquareCircuit

open Polynomial Polynomial.Chebyshev Matrix
open scoped BigOperators Polynomial
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

def companionPencil (d : ℕ) (S : Finset K) (c e : K) : K[X] :=
  C c*sitePolynomial S + C e*principal^(d/2)

theorem principal_pow_degree (d : ℕ) (heven : 2∣d) :
    ((principal (K:=K))^(d/2)).natDegree≤d := by
  rw [natDegree_pow]
  have h := principal_degree (K:=K)
  have h' := Nat.mul_le_mul_left (d/2) h
  omega

theorem companionPencil_degree (d : ℕ) (S : Finset K) (c e : K)
    (card : S.card=d) (heven : 2∣d) :
    (companionPencil d S c e).natDegree≤d :=
  natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans (sitePolynomial_degree S |>.trans card).le)
    ((natDegree_C_mul_le _ _).trans (principal_pow_degree d heven))

theorem root_of_monic_feedback (d : ℕ) (P : K[X]) (x : K)
    (degree : P.natDegree≤d) (monic : P.coeff d=1) (root : P.eval x=0) :
    x^d=∑ s∈Finset.range d, (-P.coeff s)*x^s := by
  have h : P.eval x=∑ s∈Finset.range (d+1), P.coeff s*x^s := by
    conv_lhs => rw [P.as_sum_range' (d+1) (by omega)]
    simp [eval_finsetSum,eval_monomial]
  rw [root, Finset.sum_range_succ, monic,one_mul] at h
  simp only [neg_mul,Finset.sum_neg_distrib]
  exact eq_neg_of_add_eq_zero_right h.symm

theorem cheb_coeff_top (d : ℕ) (heven : 2∣d) :
    factorCoeffs (chebFactors (K:=K) d) d=principal^(d/2) := by
  have h := factorCoeffs_top (chebFactors (K:=K) d)
  rw [chebFactors_length,show 2*(d/2)=d by omega] at h
  exact h

/-- Local word circuit with d(n+2d) probes, assuming all batch pencil
roots split and are globally distinct. -/
theorem exists_chebyshev_physical_circuit {d W N n : ℕ}
    (S : Finset K) (card : S.card=d) (roots : ∀ y∈S,(T K d).eval y=0)
    (hd : 0<d) (heven : 2∣d)
    (c e : ℕ→K) (monic : ∀ t, (companionPencil d S (c t) (e t)).coeff d=1)
    (budget : N+W≤d*d+d+1) (window : W=n+2*d) (degree : N+n≤d*(d+1))
    (x : Fin W→Fin d→K) (distinct : Function.Injective (clocks x))
    (split : ∀ t j, (companionPencil d S (c t.val) (e t.val)).eval (x t j)=0) :
    ∃ B : Matrix (Coord W d) (Coord W d) K, (∀ i j, i≤j→B i j=0) ∧
      ∃ E : K[X] →ₗ[K] (Coord W d→K), ∃ D : (Coord W d→K) →ₗ[K] K[X],
        ∀ G : K[X], G.natDegree<N → ∀ bs : List Bool, bs.length≤n →
          D (matrixWord (diagonal (clocks x)) B bs (E G)) =
            modelWord primitive (fun P=>X*P) bs G := by
  have ht (t : ℕ) : c t*(sitePolynomial S).coeff d+e t*(factorCoeffs (chebFactors d) d).coeff d=1 := by
    rw [cheb_coeff_top d heven]
    simpa [companionPencil,coeff_C_mul] using monic t
  obtain ⟨a,q,rec,ha⟩:=spectral_recovery d (d*d) S (sitePolynomial S)
    (factorCoeffs (chebFactors d)) e c (by simp [card])
    (fun j _=>factorCoeffs_degree _ _) (fun y hy=>sitePolynomial_eval S hy)
    (fun G hG=>cheb_differential_annihilator S card roots hd heven G hG) ht
  have hr (t : Fin W) (j : Fin d) :
      (x t j)^d=∑ s∈Finset.range d, a t.val s*(x t j)^s := by
    rw [root_of_monic_feedback d (companionPencil d S (c t.val) (e t.val)) (x t j)
      (companionPencil_degree d S _ _ card heven) (monic _) (split t j)]
    apply Finset.sum_congr rfl
    intro s _
    rw [ha,cheb_coeff_top d heven]
    simp [companionPencil,coeff_C_mul]
  exact exists_physical_square_circuit S card a q rec budget window degree x distinct hr

end
end RKResearch.Certified.Graded.SquareCircuit
