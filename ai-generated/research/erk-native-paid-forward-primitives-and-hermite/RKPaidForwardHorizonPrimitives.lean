module

public import RKFiniteTreeUnits
public import RKCert.ReviewedNative.ForwardNodalGain
public import RKCert.ReviewedNative.GradedGrowth
public import RKCert.ReviewedNative.ERK8PaidNodalGain

import Lean.Elab.Tactic.Omega

@[expose] public section

/-! Native forward primitive payment and actual clock-stable rank costs.
This general interface isolates the already used ERK8 paid identities
from the order-specific chart imports. -/
namespace RKResearch.Certified.Graded.ForwardPaid

open RKResearch Polynomial Module RKCert.Endpoint
open scoped Matrix Classical

section Primitives
variable {K ι : Type*} [Field K] [Fintype ι] {A : Matrix ι ι K} {p : ℕ}

theorem forward_primitive_defect_paid (units : NaturalUnits K p) (P : K[X]) {q : ℕ}
    (hp : P.natDegree≤q) (pay : q+1≤p) :
    mat A (evalNodes A P)-evalNodes A (primitive P)∈zeroSpace A (q+1) := by
  let D : K[X] →ₗ[K] (ι→K) := (mat A).comp (evalNodes A)-(evalNodes A).comp primitive
  have mono (n:ℕ) (hn:n≤q) (a:K) :
      D (monomial n a)∈zeroSpace A (q+1) := by
    have unit : ((n+1:ℕ):K)≠0 := (units _ (by omega) (by omega)).ne_zero
    have h : ((n+1:ℕ):K) • mat A (fun i=>(nodes A i)^n) -
      (fun i=>(nodes A i)^(n+1))∈zeroSpace A (n+1) := monomialStageDefect_mem A n
    have old := (zeroSpace A (n+1)).smul_mem (a/((n+1:ℕ):K)) h
    rw [smul_sub,smul_smul,div_mul_cancel₀ _ unit] at old
    apply zeroSpace_mono A (by omega : n+1≤q+1)
    change (mat A) (evalNodes A (monomial n a))-evalNodes A (primitive (monomial n a))∈_
    rw [primitive_monomial,evalNodes_monomial,evalNodes_monomial,map_smul,normTree_clockTree,normTree_clockTree]
    exact old
  change D P∈_
  rw [P.as_sum_range' (q+1) (by omega),map_sum]
  exact (zeroSpace A (q+1)).sum_mem (fun n hn=>mono n (by have :=Finset.mem_range.mp hn;omega) _)

end Primitives

section Forward
variable {K : Type*} [Field K] {s p : ℕ} {A : Matrix (Fin s) (Fin s) K}

/-- Unit-normalized canonical monomial forward defect. -/
noncomputable def normalizedForwardDefect (A : Matrix (Fin s) (Fin s) K) (j : ℕ) : Fin s → K :=
  ((j+1:ℕ):K)⁻¹ • monomialStageDefect A j

theorem normalized_forward_defect_mem (A : Matrix (Fin s) (Fin s) K) (j : ℕ) :
    normalizedForwardDefect A j ∈ zeroSpace A (j+1) :=
  (zeroSpace A (j+1)).smul_mem _ (monomialStageDefect_mem A j)

theorem normalized_forward_defect_apply_paid (units : NaturalUnits K p) (j : ℕ) (pay : j+1≤p) (i : Fin s) :
    normalizedForwardDefect A j i = mat A ((nodes A)^j) i - nodes A i^(j+1)/((j+1:ℕ):K) := by
  have hunit : ((j+1:ℕ):K) ≠ 0 := (units _ (by omega) pay).ne_zero
  change ((j+1:ℕ):K)⁻¹ *
    ((((j+1:ℕ):K) * mat A ((nodes A)^j) i) - nodes A i ^ (j+1)) = _
  rw [mul_sub,←mul_assoc,inv_mul_cancel₀ hunit,one_mul,div_eq_mul_inv,mul_comm (_⁻¹)]

theorem normalized_quadratic_defect_apply_paid (units : NaturalUnits K p) (pay : 2≤p) (i : Fin s) :
    normalizedForwardDefect A 1 i = mat A (nodes A) i - nodes A i^2/2 := by
  simpa using normalized_forward_defect_apply_paid units 1 pay i

theorem zeroSpace_strict_of_paid_separation (ha:∀i j,i≤j→A i j=0) (units : NaturalUnits K p)
    {q j:ℕ} (sep:∀a,coeffEval A q a∈zeroSpace A q→a=0) (jpos:1≤j) (jq:j+1≤q)
    (pay : j+1≤p) : zeroSpace A j<zeroSpace A (j+1) := by
  refine lt_of_le_of_ne (zeroSpace_mono A (Nat.le_succ _)) ?_
  intro he
  apply nodes_not_defect_of_separation (by omega) sep
  apply zeroSpace_mono A jq
  rw [←he,←show diag (nodes A) (1:Fin s→K)=nodes A by ext i;simp]
  apply mem_of_invariant_seed (Equiv.refl _) (mat A) (causal_mat ha) (nodes A) 1 (zeroSpace A j)
  · intro v hv
    rw [he]
    exact mat_zeroSpace_of_naturalUnits A units j pay hv
  · intro v hv
    rw [he]
    exact diag_zeroSpace A j hv
  · rw [he]
    exact zeroSpace_mono A (by omega : 2≤j+1) (forward_seed_mem A)

private theorem strict_nodal_mat (ha : ∀ i k, i ≤ k → A i k=0) :
    StrictlyCausal (mat A) := by
  intro i x y pre
  have z := causal_mat ha i (x-y) (fun k hk => sub_eq_zero.mpr (pre k hk))
  simpa only [map_sub,Pi.sub_apply,sub_eq_zero] using z

private theorem hermite_eval (A : Matrix (Fin s) (Fin s) K) (P : K[X]) :
    weightedEval (nodes A) 1 P = evalNodes A P := by
  ext i
  simp

theorem clock_invariant_outgoing_of_paid_order (ha : ∀ i k, i ≤ k → A i k=0)
    (units : NaturalUnits K p) {j : ℕ} (pay : j+1≤p)
    (sep : PolySeparated A j) {U : Submodule K (Fin s → K)}
    (sub : U ≤ zeroSpace A j) (stable : U.map (diag (nodes A)) ≤ U) :
    finrank K U + (j+1)/2 ≤ finrank K (zeroSpace A (j+1)) := by
  have hm := clock_mask_invariant (fun _ hv => stable (Submodule.mem_map_of_mem hv))
  apply ERK8PaidField.outgoing_nodal_gain_paid (nodes A) 1 U (zeroSpace A (j+1)) (mat A) (strict_nodal_mat ha)
    hm (sub.trans (zeroSpace_mono A (Nat.le_succ j)))
    (fun _ h => mat_zeroSpace_of_naturalUnits A units j pay (sub h)) _
    (fun n pos le => (units n pos (by omega)).ne_zero)
  · exact (show (j+1)/2≤j by omega).trans (failed_nodes_of_separation sep sub hm)
  · intro P hP
    rw [hermite_eval,hermite_eval]
    exact forward_primitive_defect_paid units P (by omega) pay

theorem clock_invariant_incoming_of_paid_order (ha : ∀ i k, i ≤ k → A i k=0)
    (units : NaturalUnits K p) {j : ℕ} (pay : j+1≤p) (sep : PolySeparated A (j+1))
    (stable : (zeroSpace A (j+1)).map (diag (nodes A)) ≤ zeroSpace A (j+1)) :
    finrank K (zeroSpace A j) + (j+1)/2 ≤ finrank K (zeroSpace A (j+1)) := by
  have hm := clock_mask_invariant (fun _ hv => stable (Submodule.mem_map_of_mem hv))
  apply ERK8PaidField.incoming_nodal_gain_paid (nodes A) 1 (zeroSpace A j) (zeroSpace A (j+1)) (mat A)
    (strict_nodal_mat ha) hm (zeroSpace_mono A (Nat.le_succ j))
    (fun _ h=>mat_zeroSpace_of_naturalUnits A units j pay h) _
    (fun n pos le => (units n pos (by omega)).ne_zero)
  · exact (show (j+1)/2≤j+1 by omega).trans (failed_nodes_of_separation sep le_rfl hm)
  · intro P hP
    rw [hermite_eval,hermite_eval]
    exact forward_primitive_defect_paid units P (by omega) pay

end Forward
end RKResearch.Certified.Graded.ForwardPaid
