module

public import RKPaidMinimumFiveFrame

import Lean.Elab.Tactic.Omega

@[expose] public section

/-! The rank-one quadratic line in the original separated fifth grade
earns its positive grade advances at a single, actual clock. Numerical
clock order is never used. -/

namespace RKResearch.Certified.Graded.ForwardPaid

open RKResearch Polynomial Module RKCert.OneEscape
open scoped Matrix

noncomputable section

variable {K : Type*} [Field K] {s p : ℕ}
variable {A : Matrix (Fin s) (Fin s) K}

structure LocalizedForwardFive (A : Matrix (Fin s) (Fin s) K) (i : Fin s) : Prop where
  clock_ne : nodes A i≠0
  clocks_early : ∀ j, j < i → nodes A j=0
  defect_early : ∀ j, j < i → normalizedForwardDefect A 1 j=0
  defect_value : normalizedForwardDefect A 1 i= -((nodes A i)^2)/2
  defect_ne : normalizedForwardDefect A 1 i≠0
  localized : ∀ j, nodes A j≠nodes A i → normalizedForwardDefect A 1 j=0
  shape3 : zeroSpace A 3=chain (diag (nodes A)) (K ∙ normalizedForwardDefect A 1)
    (mat A (normalizedForwardDefect A 1)) 1
  shape4 : zeroSpace A 4=chain (diag (nodes A)) (K ∙ normalizedForwardDefect A 1)
    (mat A (normalizedForwardDefect A 1)) 2
  shape5 : zeroSpace A 5=chain (diag (nodes A)) (K ∙ normalizedForwardDefect A 1)
    (mat A (normalizedForwardDefect A 1)) 3

theorem paid_localized_fifth_frame (ha : ∀ i j, i≤j → A i j=0)
    (units : NaturalUnits K p) (pay : 5≤p) (sep : PolySeparated A 5)
    (H : PaidMinimumFifthFrame A)
    (dep : diag (nodes A) (normalizedForwardDefect A 1) ∈ K ∙ normalizedForwardDefect A 1) :
    ∃ i, LocalizedForwardFive A i := by
  let c := nodes A
  let C := diag c
  let d := normalizedForwardDefect A 1
  let g := mat A d
  let U := K ∙ d
  have eqU : zeroSpace A 2=U := H.quad
  obtain ⟨i,ci,pre,dp,di,dni⟩ := paid_first_nonzero_forward_clock ha units (by omega) sep
  obtain ⟨a,eq⟩ := Submodule.mem_span_singleton.mp dep
  have ai : a=c i := mul_right_cancel₀ dni (congrFun eq i)
  have loc (j : Fin s) (h : c j≠c i) : d j=0 := by
    by_contra dj
    exact h ((mul_right_cancel₀ dj (congrFun eq j)).symm.trans ai)
  have stab : U.map C≤U := by
    rintro _ ⟨v,hv,rfl⟩
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [map_smul]
    exact U.smul_mem _ dep
  have gOut : g∉U := by
    intro hg
    apply sep.nodes_not_mem (by decide)
    apply zeroSpace_mono A (by decide : 2≤5)
    rw [eqU]
    change c∈U
    have eq1 : diag c (1 : Fin s→K)=c := by ext j; simp
    rw [← eq1]
    apply mem_of_invariant_seed (Equiv.refl _) (mat A) (causal_mat ha) c 1 U
    · intro v hv
      obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hv
      rw [map_smul]
      exact U.smul_mem _ hg
    · intro v hv
      exact stab (Submodule.mem_map_of_mem hv)
    · have two : (2:K)≠0 := by
        simpa only [Nat.cast_ofNat] using (units 2 (by decide) (by omega : 2≤p)).ne_zero
      have e : (2:K) • mat A (diag c (1 : Fin s→K)) - diag c (diag c 1)=(2:K) • d := by
        rw [eq1]
        ext j
        change (2:K)*mat A c j - c j*c j=(2:K)*d j
        have val : d j=mat A c j-c j^2/2 := normalized_quadratic_defect_apply_paid units (by omega) j
        rw [val,mul_sub,mul_comm (2:K) (c j^2/2),div_mul_cancel₀ _ two,pow_two]
      change (2:K) • mat A (diag c (1 : Fin s→K)) - diag c (diag c 1)∈U
      rw [e]
      exact U.smul_mem _ (Submodule.mem_span_singleton_self _)
  have hmem : g∈zeroSpace A 3 :=
    mat_zeroSpace_of_naturalUnits A units 2 (by omega) (normalized_forward_defect_mem A 1)
  have F3 : zeroSpace A 3=U⊔(K ∙ g) := by
    symm
    apply Submodule.eq_of_le_of_finrank_le
    · exact sup_le (by rw [←eqU]; exact zeroSpace_mono A (by decide))
        ((Submodule.span_singleton_le_iff_mem ..).mpr hmem)
    · rw [Submodule.finrank_sup_span_singleton gOut,←eqU,H.rank2,H.rank3]
  have F3' : zeroSpace A 3=chain C U g 1 := by
    rw [F3]
    simp [chain]
  have F4 : zeroSpace A 4=chain C U g 2 := by
    rw [H.step3,F3',clock_chain_next stab (by decide)]
  have F5 : zeroSpace A 5=chain C U g 3 := by
    rw [H.step4,F4,clock_chain_next stab (by decide)]
  exact ⟨i,ci,pre,dp,di,dni,loc,F3',F4,F5⟩

end
end RKResearch.Certified.Graded.ForwardPaid
