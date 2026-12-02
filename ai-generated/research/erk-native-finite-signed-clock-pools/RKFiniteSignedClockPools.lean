module

public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # Signed clock pools use actual rows and include the zero clock -/
namespace RKResearch.Certified.Graded

open Polynomial
open scoped BigOperators Classical

noncomputable section
variable {K : Type*} [Field K] {s : ℕ}

def physicalWeightSites (w : Fin s→K) : Finset (Fin s) :=
  Finset.univ.filter (fun i=>w i≠0)

def physicalWeightedClocks (c w : Fin s→K) : Finset K :=
  (physicalWeightSites w).image c

theorem mem_physical_weight_sites (w : Fin s→K) (i : Fin s) :
    i∈physicalWeightSites w ↔ w i≠0 := by
  simp [physicalWeightSites]

theorem mem_physical_weighted_clocks {c w : Fin s→K} {a : K} :
    a∈physicalWeightedClocks c w ↔ ∃ i,c i=a ∧ w i≠0 := by
  rw [physicalWeightedClocks,Finset.mem_image]
  exact ⟨fun ⟨i,hi,ci⟩=>⟨i,ci,(mem_physical_weight_sites w i).mp hi⟩,
    fun ⟨i,ci,wi⟩=>⟨i,(mem_physical_weight_sites w i).mpr wi,ci⟩⟩

def physicalClockPool (c w : Fin s→K) (a : K) : K :=
  ∑ i : Fin s,if c i=a then w i else 0

theorem physical_clock_pool_off {c w : Fin s→K} {a : K}
    (off : a∉physicalWeightedClocks c w) : physicalClockPool c w a=0 := by
  unfold physicalClockPool
  apply Finset.sum_eq_zero
  intro i _
  by_cases atA : c i=a
  · rw [ite_eq_left atA]
    by_contra nz
    exact off (mem_physical_weighted_clocks.mpr ⟨i,atA,nz⟩)
  · rw [ite_eq_right atA]

/-- Pooled moments can sum over any covering set of actual labels;
coincidence of original abscissae is permitted. -/
theorem physical_clock_pool_moment (c w : Fin s→K) (T : Finset K)
    (cover : physicalWeightedClocks c w⊆T) (k : ℕ) :
    (∑ a∈T,physicalClockPool c w a*a^k)=(∑ i : Fin s,w i*(c i)^k) := by
  unfold physicalClockPool
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases wi : w i=0
  · simp [wi]
  · have atT : c i∈T := cover (mem_physical_weighted_clocks.mpr ⟨i,rfl,wi⟩)
    rw [Finset.sum_eq_single (c i)]
    · simp
    · intro a _ an
      simp [Ne.symm an]
    · intro notIn
      exact (notIn atT).elim

/-- An independent polynomial supported on one chosen numerical
label isolates its signed score from consecutive moments. -/
theorem finite_clock_moments_detect_pool (S : Finset K) (q : K→K) (r : ℕ)
    (cap : S.card≤r) (test : ∀ k<r,∑ z∈S,q z*z^k=0) : ∀ z∈S,q z=0 := by
  intro x hx
  let P := Lagrange.basis S id x
  have d : P.natDegree<r := by
    rw [Lagrange.natDegree_basis (Set.injOn_id _) hx]
    have pos := Finset.card_pos.mpr ⟨x,hx⟩
    omega
  have ev : (∑ z∈S,q z*P.eval z)=0 := by
    rw [P.as_sum_range' r d]
    simp only [eval_finsetSum,eval_monomial,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro k hk
    have e (z : K) : q z*(P.coeff k*z^k)=P.coeff k*(q z*z^k) := by ring
    simp_rw [e,←Finset.mul_sum]
    rw [test k (Finset.mem_range.mp hk),mul_zero]
  rw [Finset.sum_eq_single x,
    show P.eval x=1 from Lagrange.eval_basis_self (Set.injOn_id _) hx,mul_one] at ev
  · exact ev
  · intro z hz ne
    rw [show P.eval z=0 from Lagrange.eval_basis_of_ne (v:=id) (Ne.symm ne) hz,mul_zero]
  · intro no
    exact (no hx).elim

theorem all_physical_clock_pools_zero_of_moments (c w : Fin s→K) (r : ℕ)
    (cap : (physicalWeightedClocks c w).card≤r)
    (zeros : ∀ k<r,(∑ i : Fin s,w i*(c i)^k)=0) :
    ∀ a,physicalClockPool c w a=0 := by
  let S := physicalWeightedClocks c w
  have z (k : ℕ) (hk : k<r) : (∑ a∈S,physicalClockPool c w a*a^k)=0 := by
    rw [physical_clock_pool_moment c w S le_rfl]
    exact zeros k hk
  intro a
  by_cases there : a∈S
  · exact finite_clock_moments_detect_pool S (physicalClockPool c w) r cap z a there
  · exact physical_clock_pool_off there

#print axioms finite_clock_moments_detect_pool
#print axioms all_physical_clock_pools_zero_of_moments

end
end RKResearch.Certified.Graded
end
