module

public import RKCert.ReviewedNative.NonsingularDefectDescent

@[expose] public section
namespace RKResearch.Certified.Graded
open Module
variable {K : Type*} [Field K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K}

/-- At ordinary order eight and width at most ten, every genuine fourth
defect is the Volterra image of an actual grade-two column, and both
spaces have dimension four. No weights or clocks are assumed distinct. -/
theorem quartic_image_of_ten (o : HasOrder 8 A b) (width : s≤10) (low : A.IsLowerTriangular)
    (nz : ∀ j,A j j≠0) :
    zeroSpace A 4=(treeSpace A 2).map (volterra A) ∧ finrank K (treeSpace A 2)=4 ∧
      finrank K (zeroSpace A 4)=4 := by
  have lo : 4≤finrank K (treeSpace A 2):=parityCensus_le_finrank o low nz 2 (by decide)
  have mid:=nonsingular_rank_step o low nz 2 3 (by decide) (by decide)
  have last:=nonsingular_rank_step o low nz 4 1 (by decide) (by decide)
  have top : finrank K (treeSpace A 6)≤s:=by
    simpa only [finrank_fin_fun] using Submodule.finrank_le (treeSpace A 6)
  change 4+finrank K (treeSpace A 2)≤finrank K (treeSpace A 4) at mid
  change 2+finrank K (treeSpace A 4)≤finrank K (treeSpace A 6) at last
  have eq:=exact_volterra_packet o low nz (j:=2) (q:=3) (by decide) (by decide)
    (show finrank K (treeSpace A 4)=4+finrank K (treeSpace A 2) by omega)
  let e : (Fin s→K)≃ₗ[K](Fin s→K):=LinearEquiv.ofBijective (volterra A)
    ⟨volterra_injective low nz,LinearMap.surjective_of_injective (volterra_injective low nz)⟩
  have rank : finrank K ((treeSpace A 2).map (volterra A))=finrank K (treeSpace A 2):=e.finrank_map_eq _
  exact ⟨eq.defect,by omega,eq.defect ▸ (by omega)⟩

end RKResearch.Certified.Graded
