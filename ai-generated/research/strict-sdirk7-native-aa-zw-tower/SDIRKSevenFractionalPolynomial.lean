module
public import SDIRKSevenScaledMonicRoot
public import SDIRKSevenAAFractionalNormIngress
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.FiniteFreeResidueLift
open Polynomial
open scoped BigOperators

noncomputable section

variable {R S A B K : Type*} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [Field K]

/-- A literal coefficient family with a fixed top slot. -/
def finitePolynomial {n : ℕ} (a : Fin (n+1)→R) : R[X] :=
  ∑ i, Polynomial.monomial i.val (a i)

theorem finitePolynomial_eval₂ {n : ℕ} (f : R→+*S) (x : S) (a : Fin (n+1)→R) :
    (finitePolynomial a).eval₂ f x=∑ i,f (a i)*x^i.val := by
  simp only [finitePolynomial,eval₂_finsetSum,eval₂_monomial]

theorem finitePolynomial_map {n : ℕ} (f : R→+*S) (a : Fin (n+1)→R) :
    (finitePolynomial a).map f=finitePolynomial (fun i=>f (a i)) := by
  simp only [finitePolynomial,Polynomial.map_sum,Polynomial.map_monomial]

theorem finitePolynomial_coeff {n : ℕ} (a : Fin (n+1)→R) (i : Fin (n+1)) :
    (finitePolynomial a).coeff i.val=a i := by
  rw [finitePolynomial,finsetSum_coeff,Finset.sum_eq_single i]
  · simp
  · intro j _ jn
    have ne : j.val≠i.val := fun e=>jn (Fin.ext e)
    simp [coeff_monomial,ne]
  · simp

theorem finitePolynomial_degree_le {n : ℕ} (a : Fin (n+1)→R) :
    (finitePolynomial a).natDegree≤n := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_monomial_le _).trans (Nat.le_of_lt_succ i.isLt)

/-- One unit denominator suffices for a whole finite family of linked
coefficient reads. Inverse denominators never enter the exact ring. -/
theorem jointFraction_common_denominator {I : Type*} [Fintype I]
    (ev : A→+*K) (red : A→+*B) (a : I→K) (b : I→B)
    (links : ∀ i, JointFraction ev red (a i) (b i)) :
    ∃ d : A, ∃ p : I→A,
      IsUnit (red d) ∧ (∀ i,ev (p i)=a i*ev d) ∧ (∀ i,red (p i)=b i*red d) := by
  classical
  choose p q qu qp qr using links
  let D := ∏ i,q i
  let E := fun i=>∏ j ∈ Finset.univ.erase i,q j
  have h (i : I) : E i*q i=D := Finset.prod_erase_mul _ q (Finset.mem_univ i)
  refine ⟨D, (fun i=>E i*p i), ?_, ?_, ?_⟩
  · unfold D
    rw [map_prod]
    exact IsUnit.prod_univ_iff.mpr qu
  · intro i
    rw [map_mul,qp,←mul_left_comm,←map_mul,h]
  · intro i
    rw [map_mul,qr,←mul_left_comm,←map_mul,h]

/-- Generate an integral polynomial of width n+1 from literal related
coefficients. Actual value is a common multiple of the exact polynomial
and reduction is a unit multiple of its literal residue polynomial. -/
theorem jointFraction_poly {n : ℕ}
    (ev : A→+*K) (red : A→+*B) (a : Fin (n+1)→K) (b : Fin (n+1)→B)
    (links : ∀ i,JointFraction ev red (a i) (b i)) :
    ∃ p : A[X], ∃ d : A,
      IsUnit (red d) ∧ p.natDegree≤n ∧
      (∀ x,p.eval₂ ev x=ev d*(finitePolynomial a).eval x) ∧
      p.map red=C (red d)*finitePolynomial b ∧
      red (p.coeff n)=red d*b (Fin.last n) := by
  obtain ⟨d,p,dunit,ea,ra⟩ := jointFraction_common_denominator ev red a b links
  refine ⟨finitePolynomial p,d,dunit,finitePolynomial_degree_le _,?_,?_,?_⟩
  · intro x
    rw [finitePolynomial_eval₂,←eval₂_id]
    rw [finitePolynomial_eval₂]
    simp only [RingHom.id_apply,ea,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · rw [finitePolynomial_map]
    unfold finitePolynomial
    simp only [ra,Finset.mul_sum,C_mul_monomial, mul_comm (red d)]
  · rw [show (finitePolynomial p).coeff n=p (Fin.last n) from finitePolynomial_coeff p (Fin.last n),ra,mul_comm]

/-- Normalize the literal residue polynomial by a checked unit in its
top coefficient, without imposing a degree hypothesis on the unknown
characteristic-zero point. -/
def finiteMonic {n : ℕ} (b : Fin (n+1)→B) (lInv : B) : B[X] :=
  finitePolynomial (fun i=>lInv*b i)

theorem finiteMonic_monic {n : ℕ} (b : Fin (n+1)→B) (lInv : B)
    (lh : lInv*b (Fin.last n)=1) :
    (finiteMonic b lInv).Monic := by
  apply monic_of_natDegree_le_of_coeff_eq_one n (finitePolynomial_degree_le _)
  exact (finitePolynomial_coeff (fun i=>lInv*b i) (Fin.last n)).trans lh

theorem finiteMonic_degree [Nontrivial B] {n : ℕ} (b : Fin (n+1)→B) (lInv : B)
    (lh : lInv*b (Fin.last n)=1) : (finiteMonic b lInv).natDegree=n := by
  apply le_antisymm (finitePolynomial_degree_le _)
  apply le_natDegree_of_ne_zero
  change (finiteMonic b lInv).coeff n≠0
  rw [show (finiteMonic b lInv).coeff n=1 from (finitePolynomial_coeff (fun i=>lInv*b i) (Fin.last n)).trans lh]
  exact one_ne_zero

theorem finiteMonic_scale {n : ℕ} (b : Fin (n+1)→B) (lInv : B)
    (lh : lInv*b (Fin.last n)=1) :
    finitePolynomial b=C (b (Fin.last n))*finiteMonic b lInv := by
  unfold finiteMonic finitePolynomial
  simp only [Finset.mul_sum,C_mul_monomial]
  apply Finset.sum_congr rfl
  intro i _
  rw [←mul_assoc,mul_comm (b (Fin.last n)) lInv,lh,one_mul]

#print axioms jointFraction_poly
#print axioms finiteMonic_monic
#print axioms finiteMonic_scale

end
end RKResearch.FiniteFreeResidueLift
end
