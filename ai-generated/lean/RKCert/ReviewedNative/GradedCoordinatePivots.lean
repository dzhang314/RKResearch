module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section
/-! Consecutive literal coordinates separate any subspace of the
claimed rank once an equal number of coordinate pivots are exhibited. -/
namespace RKResearch.Certified.Graded
open Module
variable {I K : Type*} [Fintype I] [Field K]

theorem zero_from_coordinate_pivots {n : ℕ} (U : Submodule K (I→K))
    (site : Fin n→I) (v : Fin n→I→K) (cap : finrank K U≤n) (mem : ∀ j,v j∈U)
    (piv : ∀ j,v j (site j)≠0) (tri : ∀ i j:Fin n,i<j → v j (site i)=0)
    {z : I→K} (zm : z∈U) (zeros : ∀ j,z (site j)=0) : z=0 := by
  induction n generalizing U with
  | zero =>
    have small:U=⊥:=Submodule.finrank_eq_zero.mp (by omega)
    simpa only [small,Submodule.mem_bot] using zm
  | succ n ih =>
    let at0 : (I→K)→ₗ[K] K := {
      toFun := fun f=>f (site 0)
      map_add' := fun _ _=>rfl
      map_smul' := fun _ _=>rfl }
    let V:=U⊓at0.ker
    have smaller : V<U := by
      refine lt_of_le_of_ne inf_le_left ?_
      intro eq
      have inside : v 0∈V:=eq.symm ▸ mem 0
      exact piv 0 inside.2
    have rank:=Submodule.finrank_lt_finrank_of_lt smaller
    apply ih V (fun j=>site j.succ) (fun j=>v j.succ) (by omega)
      (fun j=>⟨mem _,tri 0 _ (Fin.succ_pos j)⟩) (fun j=>piv j.succ)
      (fun i j h=>tri _ _ (by exact Nat.succ_lt_succ h)) ⟨zm,zeros 0⟩ (fun j=>zeros j.succ)

end RKResearch.Certified.Graded
