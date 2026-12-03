module

public import RKRelativeImageRank
public import RKCert.ReviewedNative.GradedPrefix
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # True rooted images and their relative pure ranks under a strict prefix -/
namespace RKResearch.Certified.Graded

open RKResearch Module

variable {K : Type*} [Field K] {s k : ℕ}
variable {A : Matrix (Fin s) (Fin s) K}

theorem treeSpace_map_prefix (strict : ∀ i j,i≤j→A i j=0)
    (hk : k≤s) (q : ℕ) :
    (treeSpace A q).map (prefixRestrict hk)=treeSpace (prefixMatrix A hk) q := by
  simp only [treeSpace,Submodule.map_span]
  congr 1
  ext v
  constructor
  · rintro ⟨_,⟨t,paid,rfl⟩,rfl⟩
    exact ⟨t,paid,(Φ_prefix strict hk t).symm⟩
  · rintro ⟨t,paid,rfl⟩
    exact ⟨_,⟨t,paid,rfl⟩,(Φ_prefix strict hk t).symm⟩

/-- The true pure-grade rank increment cannot increase when an
original strict prefix is retained, whether or not any preselected
core, head or coordinate axis loses independent restrictions. -/
theorem prefix_pure_rank_gap_le (strict : ∀ i j,i≤j→A i j=0)
    (hk : k≤s) {p q : ℕ} (pq : p≤q) :
    finrank K (zeroSpace (prefixMatrix A hk) q)+finrank K (zeroSpace A p)≤
      finrank K (zeroSpace A q)+finrank K (zeroSpace (prefixMatrix A hk) p) := by
  have gap := RKCert.RelativeImageRank.image_rank_gap_le (prefixRestrict (R:=K) hk)
    (zeroSpace_mono A pq)
  have lower := congrArg (fun F : Submodule K (Fin k → K) => finrank K F)
    (zeroSpace_prefix strict hk p)
  have upper := congrArg (fun F : Submodule K (Fin k → K) => finrank K F)
    (zeroSpace_prefix strict hk q)
  rw [lower,upper] at gap
  exact gap

theorem prefix_pure_rank_gap_preserved (strict : ∀ i j,i≤j→A i j=0)
    (hk : k≤s) {p q d : ℕ} (pq : p≤q)
    (bound : finrank K (zeroSpace A q)≤finrank K (zeroSpace A p)+d) :
    finrank K (zeroSpace (prefixMatrix A hk) q)≤
      finrank K (zeroSpace (prefixMatrix A hk) p)+d := by
  have h := prefix_pure_rank_gap_le strict hk pq
  omega

#print axioms treeSpace_map_prefix
#print axioms prefix_pure_rank_gap_le
#print axioms prefix_pure_rank_gap_preserved

end RKResearch.Certified.Graded
end
