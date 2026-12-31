module
public import RKCert.ReviewedNative.PolynomialTracking
@[expose] public section
namespace RKResearch.Certified.PolynomialTracking
open Polynomial
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K]

/-- The sample values at at most M distinct sites cannot determine the
truncated primitive through degree p≥2 at more than p distinct targets.
This is a lower bound on exact polynomial transfer, not on arbitrary RK
tableaux. The proof needs only the constant and linear coefficients of
the nodal polynomial. -/
theorem donor_card_lower (p M : ℕ) (hp : 2≤p) (S T : Finset K)
    (hT : p < T.card)
    (h : ∀ P : K[X], P.natDegree≤M →
      (∀ x∈S,P.eval x=0) → ∀ y∈T,(integrate p P).eval y=0) :
    M < S.card := by
  classical
  by_contra hm
  have hm' : S.card≤M := le_of_not_gt hm
  let P := Lagrange.nodal S id
  have hP : P.natDegree≤M := by simpa [P] using hm'
  have hS : ∀ x∈S,P.eval x=0 := fun x hx=>Lagrange.eval_nodal_at_node (v:=id) hx
  have hI : integrate p P=0 := by
    apply Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero T
    · exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast lt_of_le_of_lt (integrate_degree p P) hT)
    · exact h P hP hS
  have hcoeff (k : ℕ) (hk : k<p) : P.coeff k=0 := by
    have he := congrArg (fun Q : K[X]=>Q.coeff (k+1)) hI
    rw [coeff_integrate_succ,ite_eq_left hk,coeff_zero] at he
    exact (div_eq_zero_iff.mp he).resolve_right (by exact_mod_cast Nat.succ_ne_zero k)
  have h0 : (0:K)∈S := by
    by_contra hz
    have hne := Lagrange.eval_nodal_not_at_node (s:=S) (v:=id) (x:=0) (fun i hi h=>hz (h ▸ hi))
    exact hne (by simpa [←coeff_zero_eq_eval_zero,P] using hcoeff 0 (by omega))
  have hfac : P=X*Lagrange.nodal (S.erase 0) id := by
    change Lagrange.nodal S id=X*Lagrange.nodal (S.erase 0) id
    rw [Lagrange.nodal_eq_mul_nodal_erase h0]
    simp
  have hn := Lagrange.eval_nodal_not_at_node (s:=S.erase 0) (v:=id) (x:=0)
    (fun i hi h=> (Finset.mem_erase.mp hi).1 (id_eq i ▸ h.symm))
  have hh := hcoeff 1 (by omega)
  rw [hfac,show (1:ℕ)=0+1 from rfl,coeff_X_mul] at hh
  exact hn (by simpa [←coeff_zero_eq_eval_zero] using hh)
/-- Every exact linear transfer from distinct donor sites to at least
p nonzero target sites and the origin requires a full interpolation grid. -/
theorem donor_card_lower_of_transfer (p M : ℕ) (hp : 2≤p) (S T : Finset K)
    (hT : p < T.card) (B : K→K→K)
    (h : ∀ P : K[X], P.natDegree≤M → ∀ y∈T,
      (integrate p P).eval y=∑ x∈S,B y x*P.eval x) :
    M < S.card := by
  apply donor_card_lower p M hp S T hT
  intro P hP hS y hy
  rw [h P hP y hy]
  exact Finset.sum_eq_zero (fun x hx=>by rw [hS x hx,mul_zero])
end RKResearch.Certified.PolynomialTracking
