module

public import RKPaidForwardHorizonPrimitives
public import RKCert.ReviewedNative.NativeClockStaircase

import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

@[expose] public section

/-! The paid, separated minimal fifth-grade chart on the original
forward rows. This preparatory frame may be used before splitting
according to independence of the quadratic clock mark. -/
namespace RKResearch.Certified.Graded.ForwardPaid

open RKResearch Polynomial Module RKCert.Endpoint RKCert.OneEscape
open scoped Classical Matrix

noncomputable section

variable {K : Type*} [Field K] {s p : ℕ}
variable {A : Matrix (Fin s) (Fin s) K}

theorem paid_first_nonzero_forward_clock (ha : ∀ i j, i ≤ j → A i j = 0)
    (units : NaturalUnits K p) (pay : 2 ≤ p) (sep : PolySeparated A 5) :
    ∃ i : Fin s, nodes A i≠0 ∧ (∀ j, j < i → nodes A j=0) ∧
      (∀ j, j < i → normalizedForwardDefect A 1 j=0) ∧
      normalizedForwardDefect A 1 i= -((nodes A i)^2)/2 ∧
      normalizedForwardDefect A 1 i≠0 := by
  let S : Set (Fin s) := {i | nodes A i≠0}
  have ex : S.Nonempty := by
    by_contra dead
    have hz : nodes A=0 := by
      ext i
      by_contra nz
      exact dead ⟨i,nz⟩
    apply sep.nodes_not_mem (by decide)
    rw [hz]
    exact (zeroSpace A 5).zero_mem
  obtain ⟨i, ci, first⟩ := wellFounded_lt.has_min S ex
  have pre (j : Fin s) (hj : j < i) : nodes A j=0 := by
    by_contra a
    exact first j a hj
  have di : normalizedForwardDefect A 1 i= -((nodes A i)^2)/2 := by
    rw [normalized_quadratic_defect_apply_paid units pay,causal_mat ha i _ pre]
    ring
  have dn : normalizedForwardDefect A 1 i≠0 := by
    rw [di]
    exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ ci))
      (units 2 (by decide) pay).ne_zero
  refine ⟨i,ci,pre,?_,di,dn⟩
  intro j hj
  rw [normalized_quadratic_defect_apply_paid units pay,causal_mat ha j _ (fun k hk=>pre k (hk.trans hj)),pre j hj]
  simp

structure PaidMinimumFifthFrame (A : Matrix (Fin s) (Fin s) K) : Prop where
  rank2 : finrank K (zeroSpace A 2)=1
  rank3 : finrank K (zeroSpace A 3)=2
  rank4 : finrank K (zeroSpace A 4)=3
  rank5 : finrank K (zeroSpace A 5)=4
  quad : zeroSpace A 2=K ∙ normalizedForwardDefect A 1
  step3 : zeroSpace A 4=zeroSpace A 3⊔(zeroSpace A 3).map (diag (nodes A))
  step4 : zeroSpace A 5=zeroSpace A 4⊔(zeroSpace A 4).map (diag (nodes A))

theorem paid_minimum_fifth_frame (ha : ∀ i j, i ≤ j → A i j=0) (units : NaturalUnits K p)
    (pay : 5≤p) (sep : PolySeparated A 5) (cap : finrank K (zeroSpace A 5)≤4) :
    PaidMinimumFifthFrame A := by
  have coeff (j : ℕ) (hj : j≤5) :
      ∀ a, coeffEval A j a∈zeroSpace A j → a=0 := by
    intro a hav
    have pol := sep.mono hj
    have eq : evalNodes A (ofFn (j+1) a)=coeffEval A j a := by
      rw [evalNodes_eq_coeffEval A _ (Nat.le_of_lt_succ (ofFn_natDegree_lt (by omega) a))]
      congr 1
      ext k
      exact ofFn_coeff_eq_val_of_lt _ k.isLt
    have q := pol _ (Nat.le_of_lt_succ (ofFn_natDegree_lt (by omega) a)) (eq.symm ▸ hav)
    ext k
    have z := congrArg (fun P : K[X] => P.coeff k.val) q
    simpa only [ofFn_coeff_eq_val_of_lt _ k.isLt,coeff_zero,Pi.zero_apply] using z
  have step (j : ℕ) (lo : 1≤j) (hi : j+1≤5) :
      finrank K (zeroSpace A j)<finrank K (zeroSpace A (j+1)) :=
    Submodule.finrank_lt_finrank_of_lt
      (zeroSpace_strict_of_paid_separation ha units (coeff 5 le_rfl) lo hi (by omega))
  obtain ⟨i,_,_,_,_,di⟩ := paid_first_nonzero_forward_clock ha units (by omega) sep
  have dn : normalizedForwardDefect A 1≠0 := fun zero=>di (congrFun zero i)
  have r2lo : 1≤finrank K (zeroSpace A 2) := by
    have line : finrank K (K ∙ normalizedForwardDefect A 1)=1 := finrank_span_singleton dn
    have sub : K ∙ normalizedForwardDefect A 1≤zeroSpace A 2 :=
      ((Submodule.span_singleton_le_iff_mem ..).mpr (normalized_forward_defect_mem A 1))
    exact line.ge.trans (Submodule.finrank_mono sub)
  have s2 := step 2 (by decide) (by decide)
  have s3 := step 3 (by decide) (by decide)
  have s4 := step 4 (by decide) (by decide)
  simp only [Nat.reduceAdd] at s2 s3 s4
  have r2 : finrank K (zeroSpace A 2)=1 := by omega
  have r3 : finrank K (zeroSpace A 3)=2 := by omega
  have r4 : finrank K (zeroSpace A 4)=3 := by omega
  have r5 : finrank K (zeroSpace A 5)=4 := by omega
  have F2 : zeroSpace A 2=K ∙ normalizedForwardDefect A 1 := by
    symm
    exact Submodule.eq_of_le_of_finrank_le
      ((Submodule.span_singleton_le_iff_mem ..).mpr (normalized_forward_defect_mem A 1))
      (by rw [finrank_span_singleton dn,r2])
  refine ⟨r2,r3,r4,r5,F2,?_,?_⟩
  · apply zeroSpace_clock_step_of_unit (A:=A) (n:=3) (by
      change finrank K (zeroSpace A 4)≤finrank K (zeroSpace A 3)+1
      omega)
    intro h
    have cost := clock_invariant_outgoing_of_paid_order ha units (by omega : 3+1≤p)
      (sep.mono (by decide : 3≤5)) le_rfl h
    change finrank K (zeroSpace A 3)+2≤finrank K (zeroSpace A 4) at cost
    omega
  · apply zeroSpace_clock_step_of_unit (A:=A) (n:=4) (by
      change finrank K (zeroSpace A 5)≤finrank K (zeroSpace A 4)+1
      omega)
    intro h
    have cost := clock_invariant_outgoing_of_paid_order ha units (by omega : 4+1≤p)
      (sep.mono (by decide : 4≤5)) le_rfl h
    change finrank K (zeroSpace A 4)+2≤finrank K (zeroSpace A 5) at cost
    omega

end
end RKResearch.Certified.Graded.ForwardPaid
