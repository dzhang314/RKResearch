module
public import ERK12NativeCoprimeAnchoredNumerator
public import ERKNativeFiniteClockFactors
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12
open Polynomial CardinalPair
open scoped Classical BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

def trueCommonClockSet (M : Finset K) (Q : K[X]) : Finset K :=
  M.filter (fun x=>Q.eval x=0)

theorem mem_true_common_clock_set {M : Finset K} {Q : K[X]} {x : K} :
    x∈trueCommonClockSet M Q ↔ x∈M ∧ Q.eval x=0 :=
  Finset.mem_filter

/-- The monic fixed quintic is literally its product on the five true
model clocks. The fixed 132 scale is restored separately. -/
theorem fixed_completion_D_eq_grid_factors
    (M : Finset K) (five : M.card=5) (roots : ∀ x∈M,originalLobattoClockD x=0) :
    fixedCompletionD (K:=K)=finiteClockFactors M := by
  let H := finiteClockFactors M
  let D := fixedCompletionD (K:=K)
  have Hm : H.Monic := finite_clock_factors_monic M
  have Hd : H.natDegree=5 := (finite_clock_factors_degree M).trans five
  obtain ⟨u,rep⟩ := exact_quotient_on_full_monic_grid M H Hm (by omega)
    (finite_clock_factors_degree M) (fun x hx=>finite_clock_factors_eval_zero M hx)
    D (fun x hx=>(fixed_completion_D_is_original_root x).mpr (roots x hx))
  have Dm : D.Monic := fixed_completion_D_monic
  have nz : u≠0 := by intro u0; exact Dm.ne_zero (by rw [rep,u0,mul_zero])
  have um : u.Monic := Hm.of_mul_monic_left (rep ▸ Dm)
  have ud := show D.natDegree=5 from fixed_completion_D_degree
  rw [rep,natDegree_mul Hm.ne_zero nz,Hd] at ud
  have u0 : u=1 := um.natDegree_eq_zero.mp (by omega)
  change D=H
  rw [rep,u0,mul_one]

/-- Remove one factor for each actual common clock. Even if Q has
a multiple root there, D remains simple and D₀ is nonzero there. -/
def originalDeflatedD (M J : Finset K) : K[X] :=
  C (132:K)*finiteClockFactors (M \ J)

theorem original_deflated_D_split
    (M J : Finset K) (sub : J⊆M) (five : M.card=5)
    (roots : ∀ x∈M,originalLobattoClockD x=0) :
    originalLobattoPolynomial (K:=K)=finiteClockFactors J*originalDeflatedD M J := by
  have apart : Disjoint J (M \ J) := Finset.disjoint_sdiff
  have cover : J ∪ (M \ J)=M := Finset.union_sdiff_of_subset sub
  simp only [originalLobattoPolynomial,originalDeflatedD,fixed_completion_D_eq_grid_factors M five roots]
  have factors : finiteClockFactors M=finiteClockFactors J*finiteClockFactors (M \ J) := by
    calc
      _ = finiteClockFactors (J ∪ (M \ J)) := congrArg finiteClockFactors cover.symm
      _ = _ := by unfold finiteClockFactors; exact Finset.prod_union apart
  rw [factors]
  ac_rfl

theorem original_deflated_D_eval_ne_iff (M J : Finset K) (x : K) :
    (originalDeflatedD M J).eval x≠0 ↔ x∉M \ J := by
  simp only [originalDeflatedD,eval_mul,eval_C]
  have nz : (132:K)≠0 := by norm_num
  constructor
  · intro ne seen
    exact ne (by rw [finite_clock_factors_eval_zero _ seen,mul_zero])
  · intro absent
    exact mul_ne_zero nz (finite_clock_factors_eval_nonzero _ absent)

theorem original_deflated_D_degree (M J : Finset K) :
    (originalDeflatedD M J).natDegree=(M \ J).card := by
  have nz : (132:K)≠0 := by norm_num
  rw [originalDeflatedD,natDegree_C_mul nz,finite_clock_factors_degree]

/-- Each common model factor occurs once in the shared product.
The quotient q can retain higher multiplicities at common labels.
At numerical zero only the actual Q-origin status matters. -/
theorem common_clock_head_deflation
    (M : Finset K) (off : ∀ x∈M,x≠0) (Q : K[X]) (Q0 : Q≠0) :
    let J := trueCommonClockSet M Q
    ∃ q : K[X],Q=finiteClockFactors J*q ∧ q≠0 ∧ J.card+q.natDegree=Q.natDegree ∧
      (q.eval 0=0 ↔ Q.eval 0=0) ∧
      (∀ x∈M \ J,q.eval x≠0) := by
  dsimp only
  let J := trueCommonClockSet M Q
  obtain ⟨q,qd,rep⟩ := finite_clock_factors_divide_paid_polynomial J Q
    (s:=Q.natDegree) (Nat.le_add_left _ _) (fun x hx=>(mem_true_common_clock_set.mp hx).2)
  have q0 : q≠0 := by intro z; exact Q0 (by rw [rep,z,mul_zero])
  have dn : J.card+q.natDegree=Q.natDegree := by
    rw [rep,natDegree_mul (finite_clock_factors_monic J).ne_zero q0,finite_clock_factors_degree]
  have offJ : (0:K)∉J := fun hx=>off 0 (mem_true_common_clock_set.mp hx).1 rfl
  have oz : q.eval 0=0 ↔ Q.eval 0=0 := by
    rw [rep,eval_mul,mul_eq_zero]
    exact ⟨Or.inr,fun h=>h.resolve_left (finite_clock_factors_eval_nonzero J offJ)⟩
  refine ⟨q,rep,q0,dn,oz,fun x hx no=>?_⟩
  obtain ⟨xm,xj⟩ := Finset.mem_sdiff.mp hx
  apply xj
  apply mem_true_common_clock_set.mpr
  exact ⟨xm,by rw [rep,eval_mul,no,mul_zero]⟩

theorem common_clock_origin_spends_one_extra_degree
    (M : Finset K) (off : ∀ x∈M,x≠0) (Q : K[X]) (Q0 : Q≠0) (atZero : Q.eval 0=0) :
    (trueCommonClockSet M Q).card+1≤Q.natDegree := by
  obtain ⟨q,_,q0,deg,origin,_⟩ := common_clock_head_deflation M off Q Q0
  have pos : 1≤q.natDegree := Nat.pos_of_ne_zero (fun zero=>by
    have e := eq_C_of_natDegree_eq_zero zero
    have calc0 := origin.mpr atZero
    rw [e,eval_C] at calc0
    exact q0 (by rw [e,calc0,C_0]))
  omega

#print axioms original_deflated_D_split
#print axioms common_clock_head_deflation
#print axioms common_clock_origin_spends_one_extra_degree
end
end RKResearch.Certified.Graded.ERK12
end
