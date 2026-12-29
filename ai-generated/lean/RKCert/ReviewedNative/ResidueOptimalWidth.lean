module
public import RKCert.ReviewedNative.IdealPrefixReduction
public import RKCert.ReviewedNative.LocalPrefixBasis

@[expose] public section
namespace RKResearch.Certified.ResidueOptimalWidth
open RKResearch FiniteRootedTree PrefixRowModule PrefixBatch LocalPrefixBasis IdealPrefixReduction Module
open scoped Matrix Classical BigOperators
noncomputable section
variable {R : Type*} [CommRing R]

abbrev PrefixReduction (J : Ideal R) (p : ℕ) := Q J (feasible R p)

def stageInModule {s : ℕ} (A : Matrix (Fin s) (Fin s) R) (p : ℕ) (i : Fin s) :
    feasible R p := ⟨stagePrefix A i p,stagePrefix_mem A i p⟩

def stageResidue (J : Ideal R) {s : ℕ} (A : Matrix (Fin s) (Fin s) R) (p : ℕ) (i : Fin s) :
    PrefixReduction J p := reduce J (stageInModule A p i)

def rootInModule (p : ℕ) (z : feasible R p) : feasible R (p+1) :=
  ⟨rootRow R z.val,Submodule.subset_span ⟨z,rfl⟩⟩

def rootResidue (J : Ideal R) (p : ℕ) (z : feasible R p) : PrefixReduction J (p+1) :=
  reduce J (rootInModule p z)

def outModule {s : ℕ} (A : Matrix (Fin s) (Fin s) R) (p : ℕ) :
    (Fin s → R) →ₗ[R] feasible R p :=
  (outputMap A p).codRestrict _ (fun b => outputPrefix_mem A b p)

theorem stage_span_module {s p : ℕ} (A : Matrix (Fin s) (Fin s) R) :
    Submodule.span R (Set.range (stageInModule A p))=(outModule A p).range := by
  apply Submodule.map_injective_of_injective (Submodule.subtype_injective (feasible R p))
  rw [Submodule.map_span,←Set.range_comp,←LinearMap.range_comp]
  change Submodule.span R (Set.range (fun i => stagePrefix A i p))=(outputMap A p).range
  exact (outputMap_range A p).symm

theorem stage_span_iff (J : Ideal R) {s p : ℕ}
    (A : Matrix (Fin s) (Fin s) R) :
    Submodule.span (R ⧸ J) (Set.range (stageResidue J A p))=⊤ ↔
      (outModule A p).range ⊔ J • ⊤ = ⊤ := by
  have h := span_reduce_iff J (Set.range (stageInModule A p))
  rw [←Set.range_comp,stage_span_module] at h
  exact h

theorem root_span (J : Ideal R) (p : ℕ) :
    Submodule.span (R ⧸ J) (Set.range (rootResidue J p))=⊤ := by
  have hr : Submodule.span R (Set.range (rootInModule (R:=R) p))=⊤ := by
    apply Submodule.map_injective_of_injective (Submodule.subtype_injective (feasible R (p+1)))
    rw [Submodule.map_span,←Set.range_comp,Submodule.map_subtype_top]
    rfl
  have h := span_reduce_iff J (Set.range (rootInModule (R:=R) p))
  rw [←Set.range_comp,hr,top_sup_eq] at h
  exact h.mpr rfl

theorem restrict_stage (J : Ideal R) {s : ℕ} (A : Matrix (Fin s) (Fin s) R) (p : ℕ) (i : Fin s) :
    descended J (IdealPrefixReduction.restrictFeasible (R:=R) p) (stageResidue J A (p+1) i)=
      stageResidue J A p i := by
  rw [stageResidue,descended_reduce,stageResidue]
  congr 1

section Maximal
variable (J : Ideal R) [J.IsMaximal]
noncomputable local instance : Field (R ⧸ J) := Ideal.Quotient.field _

/-- The optimal width at one residue field is attained by an actual
explicit matrix over R itself, not merely over its localization.
The determinant trick and polynomial congruence replace exact lower
prefix generation by intrinsic residue generation. -/
theorem optimal_step {s p : ℕ} [Module.Finite R (feasible R (p+1))]
    (A : Matrix (Fin s) (Fin s) R) (hA : ∀ i j,i≤j → A i j=0)
    (hU : Submodule.span (R ⧸ J) (Set.range (stageResidue J A p))=⊤)
    (hLI : LinearIndependent (R ⧸ J) (stageResidue J A p)) :
    ∃ (n : ℕ) (B : Matrix (Fin n) (Fin n) R), n=finrank (R ⧸ J) (PrefixReduction J (p+1)) ∧
      (∀ i j,i≤j → B i j=0) ∧ Submodule.span (R ⧸ J) (Set.range (stageResidue J B (p+1)))=⊤ ∧
      LinearIndependent (R ⧸ J) (stageResidue J B (p+1)) := by
  have hold : LinearIndependent (R ⧸ J) (stageResidue J A (p+1)) := by
    apply LinearIndependent.of_comp (descended J (IdealPrefixReduction.restrictFeasible (R:=R) p))
    convert hLI using 1
    funext i
    exact restrict_stage J A p i
  obtain ⟨k,w,hk,hw,hli,hspan⟩ := extend_with_generators
    (stageResidue J A (p+1)) hold (Set.range (rootResidue J p)) (root_span J p)
  choose z hz using hw
  letI : Module.Finite R (feasible R p) :=
    Module.Finite.of_surjective (IdealPrefixReduction.restrictFeasible (R:=R) p)
      (IdealPrefixReduction.restrictFeasible_surjective p)
  obtain ⟨a,ha,happ⟩ := common_multiplier J (outModule A p).range ((stage_span_iff J A).mp hU)
  let z' (j : Fin k) : feasible R p := (1-a^p) • z j
  have hz' (j : Fin k) : (z' j).val ∈ (outputMap A p).range := by
    obtain ⟨b,hb⟩ := happ (z j) p
    exact ⟨b,congrArg Subtype.val hb⟩
  obtain ⟨B,hB,hOld,hNew⟩ := append_available_erk_rows A hA (fun j => (z' j).val) hz'
  have he : stageResidue J B (p+1) ∘ finSumFinEquiv = Sum.elim (stageResidue J A (p+1)) w := by
    funext i
    cases i with
    | inl i =>
      change reduce J (stageInModule B (p+1) (finSumFinEquiv (Sum.inl i))) =
        reduce J (stageInModule A (p+1) i)
      congr 1
      exact Subtype.ext (hOld i)
    | inr j =>
      change reduce J (stageInModule B (p+1) (finSumFinEquiv (Sum.inr j))) = w j
      rw [←hz j]
      apply reduce_eq_of_prefix_diff J
      change stagePrefix B (finSumFinEquiv (Sum.inr j)) (p+1)-rootRow R (z j).val ∈ _
      rw [hNew]
      exact scaled_root_congruence J a ha (z j)
  refine ⟨s+k,B,hk,hB,?_,?_⟩
  · rw [←he,Set.range_comp,Equiv.range_eq_univ,Set.image_univ] at hspan
    exact hspan
  · rw [←he] at hli
    have h := hli.comp (finSumFinEquiv : Fin s ⊕ Fin k ≃ Fin (s+k)).symm
      (Equiv.injective _)
    simpa [Function.comp_def] using h

theorem exists_optimal_erk (p : ℕ) (hf : Module.Finite R (feasible R p)) :
    ∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) R), n=finrank (R ⧸ J) (PrefixReduction J p) ∧
      (∀ i j,i≤j → A i j=0) ∧ Submodule.span (R ⧸ J) (Set.range (stageResidue J A p))=⊤ ∧
      LinearIndependent (R ⧸ J) (stageResidue J A p) := by
  induction p with
  | zero =>
    letI : Subsingleton (Prefix R 0) := ⟨fun f g => by
      funext t
      exfalso
      have ht := t.val.order.pos
      have hh := t.property
      omega⟩
    haveI : Subsingleton (feasible R 0) := inferInstance
    haveI : Subsingleton (PrefixReduction J 0) :=
      Function.Surjective.subsingleton (reduce_surjective (M:=feasible R 0) J)
    refine ⟨0,0,?_,fun i => Fin.elim0 i,Subsingleton.elim _ _,linearIndependent_empty_type⟩
    exact (Module.finrank_zero_of_subsingleton).symm
  | succ p ih =>
    letI : Module.Finite R (feasible R p) :=
      Module.Finite.of_surjective (IdealPrefixReduction.restrictFeasible (R:=R) p)
        (IdealPrefixReduction.restrictFeasible_surjective p)
    obtain ⟨s,A,_,hA,hU,hLI⟩ := ih inferInstance
    exact optimal_step J A hA hU hLI

theorem residue_lower {s p : ℕ} (A : Matrix (Fin s) (Fin s) R)
    (hU : Submodule.span (R ⧸ J) (Set.range (stageResidue J A p))=⊤) :
    finrank (R ⧸ J) (PrefixReduction J p) ≤ s := by
  have h := finrank_range_le_card (R:=R ⧸ J) (stageResidue J A p)
  rw [Set.finrank,hU,finrank_top,Fintype.card_fin] at h
  exact h

end Maximal

end
end RKResearch.Certified.ResidueOptimalWidth
