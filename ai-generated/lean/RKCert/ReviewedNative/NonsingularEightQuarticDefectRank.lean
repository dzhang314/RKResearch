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
  have top : finrank K (treeSpace A 6)≤s:=by
    simpa only [finrank_fin_fun] using Submodule.finrank_le (treeSpace A 6)
  have cap : finrank K (treeSpace A 6) ≤ parityCensus 8 6 := top.trans width
  have r2 : finrank K (treeSpace A 2) = 4 :=
    finrank_eq_of_tight_parity_end o low nz (j := 2) (m := 2) (by decide) cap
  have pkt : ExactVolterraPacket A 2 3 :=
    exact_volterra_packet_of_tight_parity_end o low nz (j := 2) (m := 1) (by decide) cap
  let e : (Fin s→K)≃ₗ[K](Fin s→K):=LinearEquiv.ofBijective (volterra A)
    ⟨volterra_injective low nz,LinearMap.surjective_of_injective (volterra_injective low nz)⟩
  have rank : finrank K ((treeSpace A 2).map (volterra A))=finrank K (treeSpace A 2):=e.finrank_map_eq _
  exact ⟨pkt.defect,r2,by rw [pkt.defect,rank,r2]⟩

end RKResearch.Certified.Graded
