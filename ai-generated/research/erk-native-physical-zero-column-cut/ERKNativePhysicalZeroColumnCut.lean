module
public import RKCert.ReviewedNative.ERKWeightedNativeMoments
import Mathlib.Data.Finset.Sort

@[expose] public section
namespace RKResearch.Certified.Graded

open RKResearch Reverse WeightedNative FiniteRootedTree
open scoped Matrix Classical BigOperators FiniteRootedTree

noncomputable section

variable {K : Type*} [Field K] {s n : ℕ}

/-- The increasing original physical labels of a literal retained
Finset. This is not a quotient by clock or by vector defects. -/
def physicalCropIndex (S : Finset (Fin s)) (card : S.card=n) (i : Fin n) : Fin s :=
  (S.orderIsoOfFin card i).val

def physicalCropColumn (S : Finset (Fin s)) (card : S.card=n) (v : Fin s→K) : Fin n→K :=
  fun i=>v (physicalCropIndex S card i)

def physicalCropMatrix (S : Finset (Fin s)) (card : S.card=n)
    (A : Matrix (Fin s) (Fin s) K) : Matrix (Fin n) (Fin n) K :=
  fun i j=>A (physicalCropIndex S card i) (physicalCropIndex S card j)

theorem physical_crop_index_mem (S : Finset (Fin s)) (card : S.card=n) (i : Fin n) :
    physicalCropIndex S card i∈S := (S.orderIsoOfFin card i).property

theorem exists_physical_crop_index (S : Finset (Fin s)) (card : S.card=n) {i : Fin s} (hi : i∈S) :
    ∃ j : Fin n,physicalCropIndex S card j=i := by
  let z : Fin n := (S.orderIsoOfFin card).symm ⟨i,hi⟩
  exact ⟨z,congrArg Subtype.val ((S.orderIsoOfFin card).apply_symm_apply ⟨i,hi⟩)⟩

theorem physical_crop_sum_supported (S : Finset (Fin s)) (card : S.card=n) (f : Fin s→K)
    (off : ∀ i∉S,f i=0) :
    (∑ i : Fin n,f (physicalCropIndex S card i))=∑ i,f i := by
  calc
    _ = ∑ i : S,f i.val :=
      Equiv.sum_comp (S.orderIsoOfFin card).toEquiv (fun i : S=>f i.val)
    _ = ∑ i∈S,f i := by rw [Finset.sum_coe_sort]
    _ = ∑ i,f i := Finset.sum_subset (Finset.subset_univ _) (fun i _ no=>off i no)

theorem physical_crop_strict (S : Finset (Fin s)) (card : S.card=n)
    {A : Matrix (Fin s) (Fin s) K} (strict : ∀ i j,i≤j→A i j=0) :
    ∀ i j,i≤j→physicalCropMatrix S card A i j=0 := by
  intro i j le
  apply strict
  exact (S.orderIsoOfFin card).monotone le

/-- Retained rows have no incoming edge from a deleted column.
All their ordinary rooted and clock reads may then be restricted
literally, before testing any output row. -/
def PhysicalCropNoInput (S : Finset (Fin s)) (A : Matrix (Fin s) (Fin s) K) : Prop :=
  ∀ i∈S,∀ j∉S,A i j=0

theorem physical_crop_mulVec (S : Finset (Fin s)) (card : S.card=n)
    {A : Matrix (Fin s) (Fin s) K} (clear : PhysicalCropNoInput S A)
    (v : Fin s→K) :
    physicalCropMatrix S card A *ᵥ physicalCropColumn S card v =
      physicalCropColumn S card (A *ᵥ v) := by
  funext i
  exact physical_crop_sum_supported S card (fun j=>A (physicalCropIndex S card i) j*v j)
    (fun j no=>by rw [clear _ (physical_crop_index_mem S card i) j no,zero_mul])

theorem physical_crop_nodes (S : Finset (Fin s)) (card : S.card=n)
    {A : Matrix (Fin s) (Fin s) K} (clear : PhysicalCropNoInput S A) :
    nodes (physicalCropMatrix S card A)=physicalCropColumn S card (nodes A) :=
  physical_crop_mulVec S card clear 1

theorem physical_crop_reflected_clock (S : Finset (Fin s)) (card : S.card=n)
    {A : Matrix (Fin s) (Fin s) K} (clear : PhysicalCropNoInput S A) :
    reflectedClock (physicalCropMatrix S card A)=physicalCropColumn S card (reflectedClock A) := by
  funext i
  change 1-nodes (physicalCropMatrix S card A) i=1-nodes A (physicalCropIndex S card i)
  rw [physical_crop_nodes S card clear]
  rfl

theorem physical_crop_phi (S : Finset (Fin s)) (card : S.card=n)
    {A : Matrix (Fin s) (Fin s) K} (clear : PhysicalCropNoInput S A) (t : FiniteRootedTree) :
    Φ t (physicalCropMatrix S card A)=physicalCropColumn S card (Φ t A) := by
  induction t with
  | leaf => rfl
  | butcherProduct u v hu hv =>
    simp only [Φ,hu,hv,physical_crop_mulVec S card clear]
    rfl

theorem physical_crop_pair (S : Finset (Fin s)) (card : S.card=n)
    {b : Fin s→K} (raw : ∀ i∉S,b i=0) (v : Fin s→K) :
    physicalCropColumn S card b ⬝ᵥ physicalCropColumn S card v=b ⬝ᵥ v := by
  exact physical_crop_sum_supported S card (fun i=>b i*v i) (fun i no=>by rw [raw i no,zero_mul])

theorem physical_crop_ordinary_order (S : Finset (Fin s)) (card : S.card=n)
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} (clear : PhysicalCropNoInput S A)
    (raw : ∀ i∉S,b i=0) {p : ℕ} (ho : HasOrder p A b) :
    HasOrder p (physicalCropMatrix S card A) (physicalCropColumn S card b) := by
  intro t ht
  rw [physical_crop_phi S card clear,physical_crop_pair S card raw]
  exact ho t ht

variable [CharZero K]

theorem physical_crop_beta_order (S : Finset (Fin s)) (card : S.card=n)
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} (clear : PhysicalCropNoInput S A)
    (raw : ∀ i∉S,b i=0) {m p : ℕ} (ho : HasBetaOrder m p A b) :
    HasBetaOrder m p (physicalCropMatrix S card A) (physicalCropColumn S card b) := by
  intro t ht
  have norm : normTree (physicalCropMatrix S card A) t=
      physicalCropColumn S card (normTree A t) := by
    rw [normTree,normTree,physical_crop_phi S card clear]
    rfl
  simpa only [row_apply,norm,physical_crop_pair S card raw] using ho t ht

#print axioms physical_crop_ordinary_order
#print axioms physical_crop_beta_order

end
end RKResearch.Certified.Graded
end
