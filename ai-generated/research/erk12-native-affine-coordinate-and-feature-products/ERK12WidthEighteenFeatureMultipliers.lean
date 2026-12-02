module

public import ERK12WidthEighteenNonalignedClockFibers
public import RKCert.ReviewedNative.GradedProducts
public import RKCert.ReviewedNative.ClockBlockDetection

@[expose] public section

/-! # Exact products of locally lifted numerical columns -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch RKCert.Endpoint Reverse Module

noncomputable section
variable {K : Type*} [Field K] {s : ℕ}

private theorem clock_fibre_product_mem {c : Fin s → K}
    {U V W : Submodule K (Fin s → K)}
    (mask : MaskInvariant c W) (mul : ∀ a∈U, ∀ d∈V, a*d∈W)
    {u v : Fin s → K}
    (uRead : ∀ x : K, ∃ a∈U, ∀ i, c i=x → a i=u i)
    (vRead : ∀ x : K, ∃ d∈V, ∀ i, c i=x → d i=v i) :
    u*v∈W := by
  classical
  choose a aIn aEq using uRead
  choose d dIn dEq using vRead
  let S : Finset K := Finset.univ.image c
  let part (x : K) : Fin s → K := blockMask c x (a x*d x)
  have all (x : K) : part x∈W := mask x _ (mul _ (aIn x) _ (dIn x))
  have total : (∑ x∈S,part x)=u*v := by
    funext i
    rw [Finset.sum_apply,Pi.mul_apply,Finset.sum_eq_single (c i)]
    · simp [part,blockMask,aEq _ i rfl,dEq _ i rfl]
    · intro x _ ne
      simp [part,blockMask,Ne.symm ne]
    · intro off
      exact False.elim (off (Finset.mem_image_of_mem c (Finset.mem_univ i)))
  rw [←total]
  exact W.sum_mem (fun x _=>all x)

private theorem diagonal_stable_of_annih_stable {c : Fin s → K}
    {E : Submodule K (Fin s → K)}
    (stable : (annih E).map (diag c)≤annih E) : E.map (diag c)≤E := by
  have flip := annih_map_diag (Submodule.map_le_iff_le_comap.mp stable)
  simpa only [annih_annih] using flip

variable [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- Stability under every actual quartic multiplier needs the exact
clock-fibre size-six lifts, but not multiplication closure of E4
or a single-clock condition on the first residual. -/
theorem actual_nonaligned_ninth_quartic_multipliers
    (strict : ∀ i j, i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (nonaligned : firstSeed A b≠0)
    (stable : (annih (treeSpace A 9)).map (diag (nodes A))≤annih (treeSpace A 9)) :
    ∀ u∈treeSpace A 4, ∀ v∈treeSpace A 9, u*v∈treeSpace A 9 := by
  have cstable := diagonal_stable_of_annih_stable stable
  have mask : MaskInvariant (nodes A) (treeSpace A 9) :=
    clock_mask_invariant (fun _ h=>cstable (Submodule.mem_map_of_mem h))
  intro u hu v hv
  apply clock_fibre_product_mem (U:=treeSpace A 4) (V:=treeSpace A 5) mask
  · intro x hx y hy
    exact treeSpace_mul hx hy
  · exact fun _=>⟨u,hu,fun _ _=>rfl⟩
  · intro x
    exact actual_minimum_nonaligned_grade_nine_fibre_lift strict ho f6 nonaligned x hv

/-- One-clock first residual suffices for E9 times E9 to lie in the
actual E10, even when E9 itself is not clock invariant. In particular
every pairwise product of two true feature lifts is paid by that residual. -/
theorem actual_nonaligned_ninth_eigen_products
    (strict : ∀ i j, i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (nonaligned : firstSeed A b≠0) {x : K}
    (eigen : diag (nodes A) (firstSeed A b)=x • firstSeed A b) :
    ∀ u∈treeSpace A 9, ∀ v∈treeSpace A 9, u*v∈treeSpace A 10 := by
  have eq := (actual_minimum_nonaligned_tree_ten strict ho f6 nonaligned).2
  have stable : (annih (treeSpace A 10)).map (diag (nodes A))≤annih (treeSpace A 10) := by
    rw [←eq]
    change (K ∙ firstSeed A b).map (diag (nodes A))≤K ∙ firstSeed A b
    intro v hv
    obtain ⟨w,hw,wv⟩ := Submodule.mem_map.mp hv
    obtain ⟨a,aw⟩ := Submodule.mem_span_singleton.mp hw
    rw [←wv,←aw,map_smul,eigen,smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have cstable := diagonal_stable_of_annih_stable stable
  have mask : MaskInvariant (nodes A) (treeSpace A 10) :=
    clock_mask_invariant (fun _ h=>cstable (Submodule.mem_map_of_mem h))
  intro u hu v hv
  apply clock_fibre_product_mem (U:=treeSpace A 5) (V:=treeSpace A 5) mask
  · intro a ha d hd
    exact treeSpace_mul ha hd
  · intro z
    exact actual_minimum_nonaligned_grade_nine_fibre_lift strict ho f6 nonaligned z hu
  · intro z
    exact actual_minimum_nonaligned_grade_nine_fibre_lift strict ho f6 nonaligned z hv

#print axioms actual_nonaligned_ninth_quartic_multipliers
#print axioms actual_nonaligned_ninth_eigen_products

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
