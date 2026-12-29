module
public import RKCert.ReviewedNative.LocalPrefixBasis
public import RKCert.ReviewedNative.SignatureHeightModel

@[expose] public section
namespace RKResearch.Certified.LocalUniversalWidth
open RKResearch FiniteRootedTree PrefixRowModule PrefixBatch LocalPrefixReduction LocalPrefixBasis Module
open scoped Matrix Classical BigOperators
noncomputable section
variable {R : Type*} [CommRing R] [IsLocalRing R]

noncomputable local instance : Field (K R) := Ideal.Quotient.field _

def stageInModule {s : ℕ} (A : Matrix (Fin s) (Fin s) R) (p : ℕ) (i : Fin s) :
    feasible R p := ⟨stagePrefix A i p,stagePrefix_mem A i p⟩

def stageResidue {s : ℕ} (A : Matrix (Fin s) (Fin s) R) (p : ℕ) (i : Fin s) :
    PrefixReduction (R:=R) p := reduce (stageInModule A p i)

def rootInModule (p : ℕ) (z : feasible R p) : feasible R (p+1) :=
  ⟨rootRow R z.val,Submodule.subset_span ⟨z,rfl⟩⟩

def rootResidue (p : ℕ) (z : feasible R p) : PrefixReduction (R:=R) (p+1) :=
  reduce (rootInModule p z)

theorem span_in_module_iff {p : ℕ} (S : Set (feasible R p)) :
    Submodule.span R S = ⊤ ↔ Submodule.span R (Subtype.val '' S)=feasible R p := by
  let f := (feasible R p).subtype
  have hmap := Submodule.map_span f S
  have htop := Submodule.map_subtype_top (feasible R p)
  constructor
  · intro h
    rw [h,htop] at hmap
    exact hmap.symm
  · intro h
    apply Submodule.map_injective_of_injective (Submodule.subtype_injective (feasible R p))
    rw [hmap,htop]
    exact h

theorem stage_span_iff {s p : ℕ} [Module.Finite R (feasible R p)]
    (A : Matrix (Fin s) (Fin s) R) :
    Submodule.span (K R) (Set.range (stageResidue A p))=⊤ ↔
      (outputMap A p).range=feasible R p := by
  have h := span_reduce_iff (R:=R) (Set.range (stageInModule A p))
  rw [←Set.range_comp] at h
  change Submodule.span (K R) (Set.range (stageResidue A p))=⊤ ↔ _ at h
  rw [h,span_in_module_iff,←Set.range_comp,outputMap_range]
  rfl

theorem root_span (p : ℕ) [Module.Finite R (feasible R (p+1))] :
    Submodule.span (K R) (Set.range (rootResidue (R:=R) p))=⊤ := by
  have h := span_reduce_iff (R:=R) (Set.range (rootInModule (R:=R) p))
  rw [←Set.range_comp] at h
  change Submodule.span (K R) (Set.range (rootResidue (R:=R) p))=⊤ ↔ _ at h
  rw [h,span_in_module_iff,←Set.range_comp]
  rfl

theorem restrict_stage {s : ℕ} (A : Matrix (Fin s) (Fin s) R) (p : ℕ) (i : Fin s) :
    descended (restrictFeasible (R:=R) p) (stageResidue A (p+1) i)=stageResidue A p i := by
  rw [stageResidue,descended_reduce,stageResidue]
  congr 1

/-- At the next grade, old independent stage residues remain independent.
Complete them using root rows, each realized in one new explicit stage. -/
theorem optimal_step {s p : ℕ} [Module.Finite R (feasible R (p+1))]
    (A : Matrix (Fin s) (Fin s) R) (hA : ∀ i j,i≤j → A i j=0)
    (hU : (outputMap A p).range=feasible R p)
    (hLI : LinearIndependent (K R) (stageResidue A p)) :
    ∃ (n : ℕ) (B : Matrix (Fin n) (Fin n) R), n=finrank (K R) (PrefixReduction (R:=R) (p+1)) ∧
      (∀ i j,i≤j → B i j=0) ∧ (outputMap B (p+1)).range=feasible R (p+1) ∧
      LinearIndependent (K R) (stageResidue B (p+1)) := by
  have hold : LinearIndependent (K R) (stageResidue A (p+1)) := by
    apply LinearIndependent.of_comp (descended (restrictFeasible (R:=R) p))
    convert hLI using 1
    funext i
    exact restrict_stage A p i
  obtain ⟨k,w,hk,hw,hli,hspan⟩ := extend_with_generators
    (stageResidue A (p+1)) hold (Set.range (rootResidue (R:=R) p)) (root_span p)
  choose z hz using hw
  obtain ⟨B,hB,hOld,hNew⟩ := append_chosen_erk_rows A hA hU
    (fun j => (z j).val) (fun j => (z j).property)
  have he : stageResidue B (p+1) ∘ finSumFinEquiv = Sum.elim (stageResidue A (p+1)) w := by
    funext i
    cases i with
    | inl i =>
      change reduce (stageInModule B (p+1) (finSumFinEquiv (Sum.inl i))) =
        reduce (stageInModule A (p+1) i)
      congr 1
      exact Subtype.ext (hOld i)
    | inr j =>
      change reduce (stageInModule B (p+1) (finSumFinEquiv (Sum.inr j))) = w j
      rw [←hz j]
      congr 1
      exact Subtype.ext (hNew j)
  refine ⟨s+k,B,hk,hB,?_,?_⟩
  · apply (stage_span_iff B).mp
    rw [←he,Set.range_comp,Equiv.range_eq_univ,Set.image_univ] at hspan
    exact hspan
  · rw [←he] at hli
    have h := hli.comp (finSumFinEquiv : Fin s ⊕ Fin k ≃ Fin (s+k)).symm
      (Equiv.injective _)
    simpa [Function.comp_def] using h

/-- Every finitely generated feasible prefix module over a local ring
has a universal explicit tableau with exactly its minimal generator count. -/
theorem exists_optimal_erk (p : ℕ) (hf : Module.Finite R (feasible R p)) :
    ∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) R), n=finrank (K R) (PrefixReduction (R:=R) p) ∧
      (∀ i j,i≤j → A i j=0) ∧ (outputMap A p).range=feasible R p ∧
      LinearIndependent (K R) (stageResidue A p) := by
  induction p with
  | zero =>
    letI : Subsingleton (Prefix R 0) := ⟨fun f g => by
      funext t
      exfalso
      have ht := t.val.order.pos
      have hh := t.property
      omega⟩
    haveI : Subsingleton (feasible R 0) := inferInstance
    haveI : Subsingleton (PrefixReduction (R:=R) 0) :=
      Function.Surjective.subsingleton (reduce_surjective (R:=R) (M:=feasible R 0))
    refine ⟨0,0,?_,fun i => Fin.elim0 i,Subsingleton.elim _ _,linearIndependent_empty_type⟩
    exact (Module.finrank_zero_of_subsingleton).symm
  | succ p ih =>
    letI : Module.Finite R (feasible R p) :=
      Module.Finite.of_surjective (restrictFeasible (R:=R) p) (restrictFeasible_surjective p)
    obtain ⟨s,A,_,hA,hU,hLI⟩ := ih inferInstance
    exact optimal_step A hA hU hLI

/-- No unrestricted tableau can have fewer stages than the dimension
of the intrinsic feasible residue module. -/
theorem universal_lower {s p : ℕ} [Module.Finite R (feasible R p)]
    (A : Matrix (Fin s) (Fin s) R) (hU : (outputMap A p).range=feasible R p) :
    finrank (K R) (PrefixReduction (R:=R) p) ≤ s := by
  have hs := (stage_span_iff A).mpr hU
  have h := finrank_range_le_card (R:=K R) (stageResidue A p)
  rw [Set.finrank,hs,finrank_top,Fintype.card_fin] at h
  exact h

/-- The same optimal width applies with any prescribed common diagonal. -/
theorem exists_optimal_sdirk (p : ℕ) (hf : Module.Finite R (feasible R p)) (a : R) :
    ∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) R), n=finrank (K R) (PrefixReduction (R:=R) p) ∧
      (∀ i j,i<j → A i j=0) ∧ (∀ i,A i i=a) ∧ (outputMap A p).range=feasible R p := by
  obtain ⟨n,A,hn,hA,hU,_⟩ := exists_optimal_erk p hf
  refine ⟨n,A+a • 1,hn,?_,?_,SignatureHeightModel.universal_shift A a hU⟩
  · intro i j hij
    change A i j+a*(1 : Matrix (Fin n) (Fin n) R) i j=0
    rw [hA i j hij.le,Matrix.one_apply_ne hij.ne,mul_zero,add_zero]
  · intro i
    change A i i+a*(1 : Matrix (Fin n) (Fin n) R) i i=a
    rw [hA i i le_rfl,Matrix.one_apply_eq,mul_one,zero_add]

end
end RKResearch.Certified.LocalUniversalWidth
