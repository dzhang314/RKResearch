module

public import RKCert.ReviewedNative.ClockBlockDetection
public import RKCert.ReviewedNative.RowAnnihilator

@[expose] public section

/-! # Two different active abscissae split an invariant plane -/
namespace RKResearch.Certified.Graded
open Module RKCert.Endpoint

noncomputable section
variable {K : Type*} [Field K] {s : ℕ}
variable {c r : Fin s → K} {L : Submodule K (Fin s → K)}

/-- Two named nonzero clock slices of a row in an invariant plane
span the whole plane. In particular the row has no third clock. -/
theorem invariant_plane_clock_split
    (rank : finrank K L = 2) (stable : L.map (diag c) ≤ L)
    (mem : r ∈ L) {i j : Fin s} (diff : c i ≠ c j)
    (ni : r i ≠ 0) (nj : r j ≠ 0) :
    L = K ∙ blockMask c (c i) r ⊔ K ∙ blockMask c (c j) r ∧
    (∀ k, c k ≠ c i → c k ≠ c j → r k = 0) := by
  classical
  let u := blockMask c (c i) r
  let v := blockMask c (c j) r
  have mask := clock_mask_invariant (fun z hz => stable (Submodule.mem_map_of_mem hz))
  have ui : u i = r i := by simp [u,blockMask]
  have vj : v j = r j := by simp [v,blockMask]
  have unz : u ≠ 0 := by
    intro z
    have atI := congrFun z i
    simp only [ui,Pi.zero_apply] at atI
    exact ni atI
  have voutside : v ∉ K ∙ u := by
    intro dep
    obtain ⟨a,expr⟩ := Submodule.mem_span_singleton.mp dep
    have atJ := congrFun expr j
    simp only [u,blockMask,ite_eq_right diff.symm,Pi.smul_apply,smul_eq_mul,mul_zero,vj] at atJ
    exact nj atJ.symm
  have span : K ∙ u ⊔ K ∙ v = L := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact sup_le
        ((Submodule.span_singleton_le_iff_mem ..).mpr (mask (c i) r mem))
        ((Submodule.span_singleton_le_iff_mem ..).mpr (mask (c j) r mem))
    · rw [Submodule.finrank_sup_span_singleton voutside,finrank_span_singleton unz,rank]
  refine ⟨span.symm,?_⟩
  intro k ki kj
  rw [←span] at mem
  obtain ⟨_,ha,_,hb,expr⟩ := Submodule.mem_sup.mp mem
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp ha
  obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hb
  have hk := congrFun expr k
  simp only [u,v,blockMask,ite_eq_right ki,ite_eq_right kj,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,mul_zero,add_zero] at hk
  exact hk.symm

/-- A nonzero row which is not a clock eigenvector has two actual
nonzero positions of different clocks. -/
theorem non_eigen_has_two_active_clocks
    (nonzero : r ≠ 0) (none : ∀ x : K, diag c r ≠ x • r) :
    ∃ i j, r i ≠ 0 ∧ r j ≠ 0 ∧ c i ≠ c j := by
  classical
  have nz : ∃ i, r i ≠ 0 := by
    by_contra no
    exact nonzero (funext fun i => by
      by_contra z
      exact no ⟨i,z⟩)
  obtain ⟨i,ni⟩ := nz
  by_contra no
  apply none (c i)
  funext j
  by_cases nj : r j = 0
  · simp only [diag_apply,Pi.smul_apply,smul_eq_mul,nj,mul_zero]
  · have same : c j = c i := by
      by_contra diff
      exact no ⟨i,j,ni,nj,fun e => diff e.symm⟩
    simp only [diag_apply,Pi.smul_apply,smul_eq_mul,same]

#print axioms invariant_plane_clock_split
#print axioms non_eigen_has_two_active_clocks

end
end RKResearch.Certified.Graded
