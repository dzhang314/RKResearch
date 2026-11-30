module
public import RKCert.ReviewedNative.RowAnnihilator

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open Module Reverse
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K] {ι : Type*} [Fintype ι]

private theorem mem_coordinateKernel {b v : ι→K} :
    v∈(diag b).ker ↔ ∀ i,b i*v i=0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro p i
    exact congrFun p i
  · intro p
    ext i
    exact p i

/-- Literal zero-weight coordinates; repeated clocks play no role. -/
def physicalZeroSites (b : ι→K) : Finset ι := by
  classical
  exact Finset.univ.filter (fun i=>b i=0)

@[simp] theorem mem_physicalZeroSites {b : ι→K} {i : ι} :
    i∈physicalZeroSites b ↔ b i=0 := by
  classical
  simp [physicalZeroSites]

def ghostRestrictRow (b w : ι→K) : ι→K := by
  classical
  exact fun i=>if b i=0 then w i else 0

theorem finrank_ghostSpace_eq_card (b : ι→K) :
    finrank K (((diag b).ker))=(physicalZeroSites b).card := by
  classical
  let S := physicalZeroSites b
  have outside (x : ((diag b).ker)) (i : ι) (ni : i∉S) : (x:ι→K) i=0 :=
    (mul_eq_zero.mp (mem_coordinateKernel.mp x.property i)).resolve_left
      (fun e=>ni (mem_physicalZeroSites.mpr e))
  let f : (((diag b).ker)) ≃ₗ[K] (S→K) :=
    { toFun := fun x i=>x.val i.val
      invFun := fun u=>⟨fun i=>if hi : i∈S then u ⟨i,hi⟩ else 0,
        mem_coordinateKernel.mpr (fun i=>by
          by_cases hi : i∈S
          · simp only [mem_physicalZeroSites.mp hi,zero_mul]
          · simp only [dif_neg hi,mul_zero])⟩
      left_inv := fun x=>Subtype.ext (funext (fun i=>by
        by_cases hi : i∈S
        · exact dite_eq_left hi
        · exact (dite_eq_right hi).trans (outside x i hi).symm))
      right_inv := fun y=>funext (fun i=>dite_eq_left i.property)
      map_add' := fun _ _=>rfl
      map_smul' := fun _ _=>rfl }
  rw [f.finrank_eq,Module.finrank_fintype_fun_eq_card,Fintype.card_coe]

private theorem ghost_space_complement (b : ι→K) :
    ((diag b).ker) ⊔ annih (((diag b).ker))=⊤ := by
  classical
  apply top_unique
  intro w _
  let g := ghostRestrictRow b w
  have raw : g∈((diag b).ker) := mem_coordinateKernel.mpr (fun i=>by
    by_cases z : b i=0
    · simp [z]
    · simp [g,ghostRestrictRow,z])
  have live : w-g∈annih (((diag b).ker)) := by
    apply mem_annih.mpr
    intro v hv
    simp only [row_apply,dotProduct,Pi.sub_apply]
    apply Finset.sum_eq_zero
    intro i _
    by_cases z : b i=0
    · simp [g,ghostRestrictRow,z]
    · rw [(mul_eq_zero.mp (mem_coordinateKernel.mp hv i)).resolve_left z,mul_zero]
  refine Submodule.mem_sup.mpr ⟨g,raw,w-g,live,?_⟩
  rw [add_comm,sub_add_cancel]

/-- If a row span is supported on actual ghosts, its rank is
exactly its codimension among ghost columns. Degeneracy of a pairing
on an arbitrary subspace is never assumed away: ghost support is a
literal coordinate space. -/
theorem finrank_ghost_restricted_annihilator
    {b : ι→K} {W : Submodule K (ι→K)} (raw : W≤((diag b).ker)) :
    finrank K (((diag b).ker) ⊓ annih W : Submodule K (ι→K))+finrank K W=
      finrank K (((diag b).ker)) := by
  have total : ((diag b).ker) ⊔ annih W=⊤ := top_unique
    ((ghost_space_complement b).ge.trans (sup_le_sup le_rfl (annih_antitone raw)))
  have dim := Submodule.finrank_sup_add_finrank_inf_eq (((diag b).ker)) (annih W)
  rw [total,finrank_top,Module.finrank_fintype_fun_eq_card] at dim
  have full := finrank_annih W
  omega

#print axioms finrank_ghostSpace_eq_card
#print axioms finrank_ghost_restricted_annihilator

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
