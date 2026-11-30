module
public import ERK12PhysicalPaidSlice
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.ProtectedPools

open RKResearch Module
open scoped Matrix Classical
noncomputable section
variable {K : Type*} [Field K] {s n : ℕ}

/-- The literal zero-extended original physical representative of
a vector on a chosen increasing set of coordinates. -/
def extendPhysical (e : Fin n ↪o Fin s) : (Fin n→K)→ₗ[K] (Fin s→K) :=
  LinearMap.pi fun i=>if hi : ∃ j,e j=i then LinearMap.proj hi.choose else 0

theorem extendPhysical_at (e : Fin n ↪o Fin s) (v : Fin n→K) (j : Fin n) :
    extendPhysical e v (e j)=v j := by
  classical
  have found : ∃ k,e k=e j := ⟨j,rfl⟩
  have just : found.choose=j := e.injective found.choose_spec
  simp [extendPhysical,found,just]

theorem extendPhysical_off (e : Fin n ↪o Fin s) (v : Fin n→K) {i : Fin s}
    (absent : i∉sliceSlots e) : extendPhysical e v i=0 := by
  classical
  have no : ¬∃ j,e j=i := fun there=>absent (mem_sliceSlots.mpr there)
  simp [extendPhysical,no]

theorem extendPhysical_injective (e : Fin n ↪o Fin s) :
    Function.Injective (extendPhysical (K:=K) e) := by
  intro v w eq
  ext j
  have r := congrFun eq (e j)
  simpa only [extendPhysical_at] using r

/-- More retained physical sites than scalar homogeneous tests
give a genuine nonzero original supported vector. No choice of
signed barycentric normalization is needed. -/
theorem exists_nonzero_supported_balance {m : ℕ}
    (e : Fin n ↪o Fin s) (T : (Fin s→K)→ₗ[K] (Fin m→K)) (small : m<n) :
    ∃ v : Fin s→K, v≠0 ∧ (∀ i∉sliceSlots e,v i=0) ∧ T v=0 := by
  classical
  let L := T.comp (extendPhysical e)
  have live : ∃ u∈L.ker,u≠0 := by
    by_contra no
    have bot : L.ker=⊥ := by
      apply le_antisymm _ bot_le
      intro u hu
      rw [Submodule.mem_bot]
      by_contra nonzero
      exact no ⟨u,hu,nonzero⟩
    have rank := L.finrank_range_add_finrank_ker
    have bound := Submodule.finrank_le L.range
    rw [Module.finrank_fin_fun K,bot,finrank_bot] at rank
    rw [Module.finrank_fin_fun K] at bound
    omega
  obtain ⟨u,kill,nonzero⟩ := live
  refine ⟨extendPhysical e u,?_ ,fun i off=>extendPhysical_off e u off,?_⟩
  · intro zero
    apply nonzero
    apply extendPhysical_injective e
    rwa [map_zero]
  · exact kill

#print axioms extendPhysical_at
#print axioms exists_nonzero_supported_balance

end
end RKResearch.Certified.Graded.ERK12.ProtectedPools
end
