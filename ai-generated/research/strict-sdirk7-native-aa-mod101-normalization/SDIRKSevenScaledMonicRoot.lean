module
public import SDIRKSevenMonicQuotient
public import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.FiniteFreeResidueLift

open Polynomial Module
open scoped BigOperators

noncomputable section
set_option linter.style.haveILetI false

variable {R S K : Type*} [CommRing R] [CommRing S] [CommRing K]

/-- Homogeneous monic scaling: use Y=L X with L the coefficient in
the prescribed top slot. No inverse enters the integral polynomial. -/
def scaledMonicRoot (p : R[X]) (n : Nat) : R[X] :=
  X^n+∑ i : Fin n,C (p.coeff i.val*(p.coeff n)^(n-1-i.val))*X^i.val

theorem scaledMonicRoot_monic (p : R[X]) (n : Nat) : (scaledMonicRoot p n).Monic := by
  apply monic_X_pow_add
  exact degree_sum_fin_lt (fun i : Fin n=>p.coeff i.val*(p.coeff n)^(n-1-i.val))

theorem scaledMonicRoot_degree [Nontrivial R] (p : R[X]) (n : Nat) : (scaledMonicRoot p n).natDegree=n := by
  have h : (∑ i : Fin n,C (p.coeff i.val*(p.coeff n)^(n-1-i.val))*X^i.val).degree < (n : WithBot Nat) := by
    exact degree_sum_fin_lt (fun i : Fin n=>p.coeff i.val*(p.coeff n)^(n-1-i.val))
  unfold scaledMonicRoot
  rw [natDegree_add_eq_left_of_degree_lt,natDegree_X_pow]
  simpa only [degree_X_pow] using h

theorem scaledMonicRoot_eval (p : R[X]) (n : Nat) (hn : 0<n) (hd : p.natDegree≤n)
    (ρ : R→+*K) (x : K) :
    (scaledMonicRoot p n).eval₂ ρ (ρ (p.coeff n)*x)=ρ (p.coeff n)^(n-1)*p.eval₂ ρ x := by
  let L := ρ (p.coeff n)
  have pn : p.natDegree<n+1 := by omega
  rw [scaledMonicRoot,eval₂_add,eval₂_X_pow,eval₂_finsetSum,eval₂_eq_sum_range' ρ pn,Finset.sum_range_succ]
  simp only [eval₂_mul,eval₂_C,eval₂_pow,eval₂_X,map_mul,map_pow]
  change (L*x)^n+(∑ i : Fin n,ρ (p.coeff i.val)*L^(n-1-i.val)*(L*x)^i.val)=
    L^(n-1)*((∑ i∈Finset.range n,ρ (p.coeff i)*x^i)+L*x^n)
  have q (i : Fin n) : ρ (p.coeff i.val)*L^(n-1-i.val)*(L*x)^i.val=
      L^(n-1)*(ρ (p.coeff i.val)*x^i.val) := by
    rw [mul_pow]
    calc
      _ = (L^(n-1-i.val)*L^i.val)*(ρ (p.coeff i.val)*x^i.val) := by ring
      _ = _ := by rw [←pow_add,show n-1-i.val+i.val=n-1 by have := i.isLt; omega]
  simp_rw [q,←Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun i : Nat=>ρ (p.coeff i)*x^i) n]
  have c : L^n=L^(n-1)*L := by
    conv_lhs => rw [show n=n-1+1 by omega]
    rw [pow_succ]
  rw [mul_pow,c]
  ring

/-- The normalized residue quotient can be used directly, despite taking
an integral scaled root Y in the exact algebra. -/
theorem scaledRoot_over_residue (ρ : R→+*S) (p : R[X]) (q : S[X])
    (n : Nat) (hn : 0<n) (hd : p.natDegree≤n)
    (h : p.map ρ=C (ρ (p.coeff n))*q) :
    (scaledMonicRoot p n).eval₂ ((algebraMap S (MonicQuotient.Q q)).comp ρ)
      (algebraMap S (MonicQuotient.Q q) (ρ (p.coeff n))*MonicQuotient.root q)=0 := by
  let g : S→+*MonicQuotient.Q q := algebraMap S (MonicQuotient.Q q)
  show (scaledMonicRoot p n).eval₂ (g.comp ρ) ((g.comp ρ) (p.coeff n)*MonicQuotient.root q)=0
  have z : q.eval₂ g (MonicQuotient.root q)=0 :=
    (MonicQuotient.eval₂_root q q).trans (MonicQuotient.mk_self q)
  rw [scaledMonicRoot_eval p n hn hd,←eval₂_map,h,eval₂_mul,z,mul_zero,mul_zero]

variable [Nontrivial R] [Nontrivial S]

/-- A power basis in Y reduces to the ordinary S basis scaled by the
units L^i. This establishes the exact finite-free lifting hypotheses
without any reduction of a prospective characteristic-zero point. -/
theorem scaledBasis_compatible (ρ : R→+*S) (p : R[X]) (q : S[X])
    (n : Nat) (hn : 0<n) (hd : p.natDegree≤n) (m : q.Monic) (qdeg : q.natDegree=n)
    (u : IsUnit (ρ (p.coeff n))) (h : p.map ρ=C (ρ (p.coeff n))*q) :
    let P := scaledMonicRoot p n
    let l := ρ (p.coeff n)
    let red := MonicQuotient.ev P ((algebraMap S (MonicQuotient.Q q)).comp ρ)
      (algebraMap S (MonicQuotient.Q q) l*MonicQuotient.root q) (scaledRoot_over_residue ρ p q n hn hd h)
    Compatible ρ red (MonicQuotient.basis (scaledMonicRoot_monic p n) (scaledMonicRoot_degree p n))
      ((MonicQuotient.basis m qdeg).isUnitSMul (w:=fun i : Fin n=>l^i.val) (fun i=>u.pow i.val)) := by
  dsimp only
  apply compatible_of_basis_vectors
  · intro r
    exact MonicQuotient.ev_algebraMap _ _ _ _ r
  · intro i
    rw [MonicQuotient.basis_pow, map_pow,MonicQuotient.ev_root,
      Basis.isUnitSMul_apply,MonicQuotient.basis_pow,mul_pow]
    rw [←map_pow]
    exact (Algebra.smul_def (R:=S) (A:=MonicQuotient.Q q) _ _).symm

#print axioms scaledMonicRoot_eval
#print axioms scaledBasis_compatible

end
end RKResearch.FiniteFreeResidueLift
end
