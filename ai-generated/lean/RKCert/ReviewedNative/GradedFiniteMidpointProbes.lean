module

public import RKCert.ReviewedNative.NonsingularDefectDescent

@[expose] public section
namespace RKResearch.Certified.Graded
variable {K : Type*} [Field K] {s p : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K}

/-- The finite family of q+1 paid probes, not all clock powers,
detects the clock component in an exact Volterra split. -/
theorem ExactVolterraPacket.zero_of_paid_probes {j q : ℕ} {v : Fin s→K}
    (split : ExactVolterraPacket A j q) (o : HasOrder p A b)
    (grade : q≤j+2) (pay : q+j+3≤p) (mem : v∈treeSpace A (j+2))
    (z : ∀ i : Fin (q+1),probe A b i.val v=0) : v∈zeroSpace A (j+2) := by
  rw [split.split] at mem
  obtain ⟨u,hu,w,hw,rfl⟩:=Submodule.mem_sup.mp mem
  obtain ⟨a,rfl⟩:=hu
  have pure : w∈zeroSpace A (j+2):=split.defect.symm ▸ hw
  have gone : a=0:=by
    apply paid_coeffEval_eq_zero o (by omega)
    intro i
    have t : probe A b i.val w=0:=probe_zeroSpace o (by have hi:=i.isLt;omega) pure
    simpa only [map_add,t,add_zero] using z i
  rwa [gone,map_zero,zero_add]

end RKResearch.Certified.Graded
