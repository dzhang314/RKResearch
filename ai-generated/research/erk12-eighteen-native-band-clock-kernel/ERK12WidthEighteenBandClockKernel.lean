module
public import ERK12WidthEighteenReverseBand

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.OneEscape RKCert.Endpoint.WeightedClock
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K] {s : ℕ}

/-- With a genuine additional numerical label, asking one more
physical clock mark to remain in a weighted band removes exactly
the last polynomial degree. The number of actual rows may repeat. -/
theorem weightedBand_clock_preimage_exact (c h : Fin s→K) {k : ℕ}
    (positive : 0<k) (many : k+1≤(weightedSites c h).card) :
    weightedBand c h k⊓(weightedBand c h k).comap (diag c)=weightedBand c h (k-1) := by
  let Y := diag c
  let B := weightedBand c h k
  let V := weightedBand c h (k-1)
  let Z := B⊓B.comap Y
  have inside : V≤Z := by
    intro v hv
    obtain ⟨P,d,rfl⟩ := mem_weightedBand.mp hv
    apply Submodule.mem_inf.mpr
    have fit : P.degree < (k : WithBot ℕ) :=
      d.trans_le (by exact_mod_cast Nat.sub_le k 1)
    refine ⟨mem_weightedBand.mpr ⟨P,fit,rfl⟩,?_⟩
    change Y (weightedEval c h P)∈weightedBand c h k
    have marked : (X*P).degree < (k : WithBot ℕ) := by
      by_cases zero : P=0
      · simp [zero]
      have o := (natDegree_lt_iff_degree_lt zero).mpr d
      apply (natDegree_lt_iff_degree_lt (mul_ne_zero X_ne_zero zero)).mp
      rw [natDegree_X_mul zero]
      omega
    refine mem_weightedBand.mpr ⟨X*P,marked,?_⟩
    funext i
    simp only [Y,weightedEval_apply,eval_mul,eval_X,diag_apply,mul_assoc]
  have step : B⊔B.map Y=weightedBand c h (k+1) := by
    change weightedBand c h k ⊔ (weightedBand c h k).map (diag c)=_
    simp only [weightedBand_eq_actual_clock_chain]
    exact clock_chain_next (T:=Y) (U:=⊥) (w:=h) (by simp) positive
  have bRank : finrank K B=k := weightedBand_rank _ _ _ (by omega)
  have vRank : finrank K V=k-1 := weightedBand_rank _ _ _ (by omega)
  have more : finrank K (weightedBand c h (k+1))=k+1 := weightedBand_rank _ _ _ many
  have nonStable : ¬ B.map Y≤B := by
    intro stable
    rw [sup_eq_left.mpr stable] at step
    rw [←step,bRank] at more
    omega
  have proper : Z<B := by
    refine lt_of_le_of_ne inf_le_left ?_
    intro eq
    apply nonStable
    apply Submodule.map_le_iff_le_comap.mpr
    exact eq.ge.trans (show Z≤B.comap Y from inf_le_right)
  have zRank := Submodule.finrank_lt_finrank_of_lt proper
  exact (Submodule.eq_of_le_of_finrank_le inside (by omega)).symm

/-- Exact original dual of a diagonal-advanced numerical bank. -/
theorem annih_sup_map_diag_exact (V : Submodule K (Fin s→K)) (c : Fin s→K) :
    annih (V⊔V.map (diag c))=annih V⊓(annih V).comap (diag c) := by
  ext v
  simp only [Submodule.mem_inf]
  constructor
  · intro hv
    refine ⟨annih_antitone le_sup_left hv,?_⟩
    change diag c v∈annih V
    apply mem_annih.mpr
    intro w hw
    rw [row_diag]
    exact mem_annih.mp hv _
      ((show V.map (diag c)≤V⊔V.map (diag c) from le_sup_right) (Submodule.mem_map_of_mem hw))
  · rintro ⟨hv,adv⟩
    change diag c v∈annih V at adv
    apply mem_annih.mpr
    intro x hx
    obtain ⟨u,hu,vC,hc,rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨w,hw,rfl⟩ := hc
    rw [map_add,mem_annih.mp hv u hu,←row_diag]
    rw [mem_annih.mp adv w hw,zero_add]

#print axioms weightedBand_clock_preimage_exact
#print axioms annih_sup_map_diag_exact

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
