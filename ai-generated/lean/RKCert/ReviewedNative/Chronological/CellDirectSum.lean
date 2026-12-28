module
public import RKCert.ReviewedNative.Chronological.PathClosureBudget
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section
namespace RKResearch.Certified.Graded.Chronological
open Module
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] {n c : ℕ}

/-- An actual ordered partition of physical indices into contiguous cells. -/
structure CellPartition (n c : ℕ) where
  cell : Fin n→Fin c
  lo : Fin c→ℕ
  hi : Fin c→ℕ
  mono : Monotone cell
  interval_iff : ∀ k j,cell j=k ↔ lo k ≤ j.val ∧ j.val < hi k

abbrev CellPartition.Indices (P : CellPartition n c) (k : Fin c) :=
  intervalCoordinates (P.lo k) (P.hi k) n

def CellPartition.read (P : CellPartition n c) (k : Fin c) :
    (Fin n→K)→ₗ[K] (P.Indices k→K) := intervalRead (P.lo k) (P.hi k)

def CellPartition.insert (P : CellPartition n c) (k : Fin c) :
    (P.Indices k→K)→ₗ[K] (Fin n→K) := intervalInsert (P.lo k) (P.hi k)

def CellPartition.assemble (P : CellPartition n c) :
    (∀ k : Fin c,P.Indices k→K)→ₗ[K] (Fin n→K) where
  toFun v i := v (P.cell i) ⟨i,(P.interval_iff _ _).mp rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem CellPartition.read_assemble (P : CellPartition n c)
    (v : ∀ k : Fin c,P.Indices k→K) (k : Fin c) :
    P.read k (P.assemble v)=v k := by
  funext i
  obtain ⟨j,hj⟩ := i
  have he : P.cell j=k := (P.interval_iff k j).mpr hj
  subst k
  rfl

theorem CellPartition.assemble_read (P : CellPartition n c) (v : Fin n→K) :
    P.assemble (fun k=>P.read k v)=v := rfl

def CellPartition.directSpace (P : CellPartition n c)
    (U : ∀ k : Fin c,Submodule K (P.Indices k→K)) : Submodule K (Fin n→K) :=
  iInf (fun k=>(U k).comap (P.read k))

theorem CellPartition.mem_directSpace (P : CellPartition n c)
    (U : ∀ k : Fin c,Submodule K (P.Indices k→K)) (z : Fin n→K) :
    z∈P.directSpace U ↔ ∀ k,P.read k z∈U k := by
  simp [CellPartition.directSpace,Submodule.mem_iInf,Submodule.mem_comap]

/-- The direct-space definition is the literal product of its
local sections, not merely a dimension inequality. -/
def CellPartition.directSpaceEquiv (P : CellPartition n c)
    (U : ∀ k : Fin c,Submodule K (P.Indices k→K)) :
    P.directSpace U≃ₗ[K] (∀ k : Fin c,U k) where
  toFun z k := ⟨P.read k z.val,(P.mem_directSpace U z.val).mp z.property k⟩
  invFun z := ⟨P.assemble (fun k=>(z k).val),(P.mem_directSpace U _).mpr
    (fun k=>by rw [P.read_assemble]; exact (z k).property)⟩
  left_inv := fun z=>Subtype.ext (P.assemble_read z.val)
  right_inv := fun z=>by funext k; apply Subtype.ext; exact P.read_assemble _ k
  map_add' u v := by funext k; apply Subtype.ext; exact map_add _ _ _
  map_smul' a v := by funext k; apply Subtype.ext; exact map_smul _ _ _

theorem CellPartition.directSpace_finrank (P : CellPartition n c)
    (U : ∀ k : Fin c,Submodule K (P.Indices k→K)) :
    finrank K (P.directSpace U)=∑ k,finrank K (U k) := by
  rw [(P.directSpaceEquiv U).finrank_eq,Module.finrank_pi_fintype]

theorem CellPartition.directSpace_mono (P : CellPartition n c)
    {U V : ∀ k : Fin c,Submodule K (P.Indices k→K)} (h : ∀ k,U k ≤ V k) :
    P.directSpace U ≤ P.directSpace V := by
  intro z hz
  exact (P.mem_directSpace V z).mpr (fun k=>h k ((P.mem_directSpace U z).mp hz k))

theorem CellPartition.directSpace_sup (P : CellPartition n c)
    (U V : ∀ k : Fin c,Submodule K (P.Indices k→K)) :
    P.directSpace U⊔P.directSpace V=P.directSpace (fun k=>U k⊔V k) := by
  apply le_antisymm
  · exact sup_le (P.directSpace_mono (fun _=>le_sup_left)) (P.directSpace_mono (fun _=>le_sup_right))
  · intro z hz
    have h := (P.mem_directSpace (fun k=>U k⊔V k) z).mp hz
    choose u hu v hv he using fun k=>Submodule.mem_sup.mp (h k)
    refine Submodule.mem_sup.mpr ⟨P.assemble u,?_,P.assemble v,?_,?_⟩
    · apply (P.mem_directSpace U _).mpr
      intro k
      rw [P.read_assemble]
      exact hu k
    · apply (P.mem_directSpace V _).mpr
      intro k
      rw [P.read_assemble]
      exact hv k
    · rw [← map_add]
      have he' : u+v=fun k=>P.read k z := funext he
      rw [he',P.assemble_read]

theorem CellPartition.read_insert_same (P : CellPartition n c) (k : Fin c) (z : P.Indices k→K) :
    P.read k (P.insert k z)=z := intervalRead_insert _ _ z

theorem CellPartition.read_insert_other (P : CellPartition n c) (k l : Fin c) (h : k≠l)
    (z : P.Indices l→K) : P.read k (P.insert l z)=0 := by
  funext i
  have hn : ¬(P.lo l ≤ i.val.val ∧ i.val.val < P.hi l) := by
    intro he
    exact h (((P.interval_iff k i.val).mpr i.property).symm.trans ((P.interval_iff l i.val).mpr he))
  change (if he : P.lo l ≤ i.val.val ∧ i.val.val < P.hi l then z ⟨i.val,he⟩ else 0)=0
  rw [dif_neg hn]

theorem CellPartition.insert_mem_directSpace (P : CellPartition n c)
    (U : ∀ k : Fin c,Submodule K (P.Indices k→K)) (k : Fin c)
    (z : P.Indices k→K) (hz : z∈U k) : P.insert k z∈P.directSpace U := by
  apply (P.mem_directSpace U _).mpr
  intro l
  by_cases h : l=k
  · subst l
    rwa [P.read_insert_same]
  · rw [P.read_insert_other _ _ h]
    exact Submodule.zero_mem _

theorem CellPartition.sum_insert_read (P : CellPartition n c) (z : Fin n→K) :
    (∑ k,P.insert k (P.read k z))=z := by
  funext i
  rw [Finset.sum_apply,Finset.sum_eq_single (P.cell i)]
  · change (if h : P.lo (P.cell i) ≤ i.val ∧ i.val < P.hi (P.cell i) then z i else 0)=z i
    rw [dif_pos ((P.interval_iff _ _).mp rfl)]
  · intro k _ hk
    have he : ¬(P.lo k ≤ i.val ∧ i.val < P.hi k) := fun h=>hk ((P.interval_iff k i).mpr h).symm
    change (if h : P.lo k ≤ i.val ∧ i.val < P.hi k then z i else 0)=0
    rw [dif_neg he]
  · simp


/-- Actual rectangular block of an endomorphism between two cells. -/
def CellPartition.blockMap (P : CellPartition n c)
    (A : End K (Fin n→K)) (l k : Fin c) : (P.Indices k→K)→ₗ[K] (P.Indices l→K) :=
  (P.read l).comp (A.comp (P.insert k))

theorem CellPartition.directSpace_maps (P : CellPartition n c)
    (U V : ∀ k : Fin c,Submodule K (P.Indices k→K)) (A : End K (Fin n→K))
    (h : ∀ l k z,z∈U k→P.blockMap A l k z∈V l) :
    ∀ z∈P.directSpace U,A z∈P.directSpace V := by
  intro z hz
  apply (P.mem_directSpace V _).mpr
  intro l
  have he : P.read l (A z)=∑ k,P.blockMap A l k (P.read k z) := by
    have hh := congrArg (fun w=>P.read l (A w)) (P.sum_insert_read z)
    rw [map_sum,map_sum] at hh
    exact hh.symm
  rw [he]
  apply Submodule.sum_mem
  intro k _
  exact h l k _ ((P.mem_directSpace U z).mp hz k)

/-- If crossed blocks already land in the original target cell
space, the total escape space is precisely the direct sum of the
individual diagonal escape spaces. -/
theorem CellPartition.directSpace_escape (P : CellPartition n c)
    (U : ∀ k : Fin c,Submodule K (P.Indices k→K)) (A : End K (Fin n→K))
    (h : ∀ l k,l≠k→∀ z∈U k,P.blockMap A l k z∈U l) :
    P.directSpace U⊔(P.directSpace U).map A=
      P.directSpace (fun k=>U k⊔(U k).map (P.blockMap A k k)) := by
  let W := P.directSpace U
  let H := fun k=>U k⊔(U k).map (P.blockMap A k k)
  apply le_antisymm
  · apply sup_le
    · exact P.directSpace_mono (fun _=>le_sup_left)
    · rintro _ ⟨z,hz,rfl⟩
      apply P.directSpace_maps U H A _ z hz
      intro l k w hw
      by_cases he : l=k
      · subst l
        exact Submodule.mem_sup_right (Submodule.mem_map_of_mem hw)
      · exact Submodule.mem_sup_left (h l k he w hw)
  · intro z hz
    rw [← P.sum_insert_read z]
    apply Submodule.sum_mem
    intro k _
    have hk := (P.mem_directSpace H z).mp hz k
    obtain ⟨u,hu,_,⟨v,hv,rfl⟩,he⟩ := Submodule.mem_sup.mp hk
    rw [← he,map_add]
    apply (W⊔W.map A).add_mem
    · exact Submodule.mem_sup_left (P.insert_mem_directSpace U k u hu)
    · have hAv : A (P.insert k v)∈W.map A :=
        Submodule.mem_map_of_mem (P.insert_mem_directSpace U k v hv)
      have hdiff : A (P.insert k v)-P.insert k (P.blockMap A k k v)∈W := by
        apply (P.mem_directSpace U _).mpr
        intro l
        rw [map_sub]
        by_cases he : l=k
        · subst l
          rw [P.read_insert_same]
          change P.blockMap A k k v-P.blockMap A k k v∈U k
          rw [sub_self]
          exact Submodule.zero_mem _
        · rw [P.read_insert_other _ _ he,sub_zero]
          exact h l k he v hv
      have he' := (W⊔W.map A).sub_mem (Submodule.mem_sup_right hAv) (Submodule.mem_sup_left hdiff)
      rwa [sub_sub_cancel] at he'

theorem CellPartition.directSpace_escape_finrank (P : CellPartition n c)
    (U : ∀ k : Fin c,Submodule K (P.Indices k→K)) (A : End K (Fin n→K))
    (h : ∀ l k,l≠k→∀ z∈U k,P.blockMap A l k z∈U l) :
    clockEscapeDimension A (P.directSpace U)=∑ k,clockEscapeDimension (P.blockMap A k k) (U k) := by
  dsimp [clockEscapeDimension]
  rw [P.directSpace_escape U A h,P.directSpace_finrank,P.directSpace_finrank]
  exact (Finset.sum_tsub_distrib Finset.univ (fun k _=>Submodule.finrank_mono (show U k ≤ U k⊔(U k).map (P.blockMap A k k) from le_sup_left))).symm

end
end RKResearch.Certified.Graded.Chronological
