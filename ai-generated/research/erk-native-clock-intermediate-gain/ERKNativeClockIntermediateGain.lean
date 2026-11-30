module
public import RKCert.ReviewedNative.ForwardNodalGain

@[expose] public section
namespace RKResearch.Certified.Graded

open RKResearch Polynomial Module RKCert.Endpoint

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Relative image charge for an intermediate bank. An unrestricted new
image is charged only upstairs; the advance of F already lands in H. -/
theorem finrank_intermediate_image_charge
    {F U H : Submodule K V} (lower : F≤U) (M : V→ₗ[K]V)
    (already : ∀ v∈F,M v∈H) :
    finrank K (H ⊔ U.map M : Submodule K V)+finrank K F≤finrank K H+finrank K U := by
  let Z : Submodule K V := H ⊔ U.map M
  let f := (H.mkQ.comp M).domRestrict U
  let g := H.mkQ.domRestrict Z
  have overlap : LinearMap.range g≤LinearMap.range f := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨h,hh,_,⟨u,hu,rfl⟩,eq⟩ := Submodule.mem_sup.mp x.property
    refine ⟨⟨u,hu⟩,?_⟩
    change H.mkQ (M u)=H.mkQ (x:V)
    have silent : H.mkQ h=0 := (Submodule.Quotient.mk_eq_zero H).mpr hh
    rw [←eq,map_add,silent,zero_add]
  have contain : F.comap U.subtype≤LinearMap.ker f := by
    intro u mem
    change (u:V)∈F at mem
    change H.mkQ (M (u:V))=0
    exact (Submodule.Quotient.mk_eq_zero H).mpr (already _ mem)
  have kg : LinearMap.ker g=H.comap Z.subtype := by
    ext x
    exact Submodule.Quotient.mk_eq_zero H
  have r₁ := f.finrank_range_add_finrank_ker
  have r₂ := g.finrank_range_add_finrank_ker
  have r₃ := Submodule.finrank_mono overlap
  have r₄ := Submodule.finrank_mono contain
  rw [(Submodule.comapSubtypeEquivOfLe lower).finrank_eq] at r₄
  rw [kg,(Submodule.comapSubtypeEquivOfLe (le_sup_left : H≤Z)).finrank_eq] at r₂
  change finrank K Z+finrank K F≤finrank K H+finrank K U
  omega

variable [CharZero K] {s j : ℕ} {A : Matrix (Fin s) (Fin s) K}

/-- True primitive gain across a clock-invariant intermediate, without
clock invariance of either actual endpoint. Only primitive defects
through original grade j+1 are used. -/
theorem clock_invariant_intermediate_gain
    (strict : ∀ i k,i≤k→A i k=0) (separation : PolySeparated A (j+1))
    {U : Submodule K (Fin s→K)} (lower : zeroSpace A j≤U)
    (upper : U≤zeroSpace A (j+1)) (stable : U.map (diag (nodes A))≤U)
    (r : ℕ) (paid : 2*r≤j+1) :
    finrank K (zeroSpace A j)+r≤finrank K (zeroSpace A (j+1)) := by
  let Z : Submodule K (Fin s→K) := zeroSpace A (j+1) ⊔ U.map (mat A)
  have masks := clock_mask_invariant (fun _ hv=>stable (Submodule.mem_map_of_mem hv))
  have enough := failed_nodes_of_separation separation upper masks
  have loan := finrank_intermediate_image_charge (H:=zeroSpace A (j+1))
    lower (mat A) (fun _ h=>mat_zeroSpace_charZero A j h)
  have e (P : K[X]) : weightedEval (nodes A) (1:Fin s→K) P=evalNodes A P := by
    ext i
    simp
  have gain : finrank K U+r≤finrank K Z := by
    refine ordered_hermite_outgoing (Equiv.refl _) _ (causal_mat strict) _
      (1 : Fin s→K) U Z masks (upper.trans le_sup_left) ?_ r (by omega) ?_
    · intro v mem
      exact (show U.map (mat A) ≤ Z from le_sup_right) (Submodule.mem_map_of_mem mem)
    · intro P pd
      rw [e,e]
      exact (show zeroSpace A (j+1) ≤ Z from le_sup_left)
        (primitive_defect A P (by omega : P.natDegree≤j))
  change finrank K Z+finrank K (zeroSpace A j)≤_ at loan
  omega

#print axioms finrank_intermediate_image_charge
#print axioms clock_invariant_intermediate_gain

end RKResearch.Certified.Graded
end
