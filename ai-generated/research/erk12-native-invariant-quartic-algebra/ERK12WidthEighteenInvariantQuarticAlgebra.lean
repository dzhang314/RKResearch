module

public import ERK12WidthEighteenNonalignedClockFibers
public import RKCert.ReviewedNative.ForwardNodalGain
public import RKCert.ReviewedNative.GradedProducts

@[expose] public section

/-! # A minimum quartic rank-four invariant numerical room is an algebra -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch RKCert.Endpoint Reverse Module
open scoped Matrix

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

theorem actual_quartic_four_pure_five_clock_step
    (strict : ∀ i j, i ≤ j → A i j=0) (ho : HasOrder 12 A b)
    (f4 : WidthPureRank A 4=4) :
    zeroSpace A 5 = zeroSpace A 4 ⊔ (zeroSpace A 4).map (diag (nodes A)) := by
  have f5 := actual_width18_quintic_pure_rank_five strict ho
  apply zeroSpace_clock_step_of_unit (n:=4)
  · change WidthPureRank A 5 ≤ WidthPureRank A 4+1
    omega
  · intro stable
    have sep := PolySeparated.of_coeff (explicit_coeff_separated strict ho (q:=4) (by decide))
    have gain := clock_invariant_outgoing (j:=4) strict sep le_rfl stable
    change WidthPureRank A 4 + 2 ≤ WidthPureRank A 5 at gain
    omega

/-- The actual order-six-size columns on any one clock, not only their
pure components, all have a representative already at size five. -/
theorem actual_quartic_four_tree_five_fibre_lift
    (strict : ∀ i j, i ≤ j → A i j=0) (ho : HasOrder 12 A b)
    (f4 : WidthPureRank A 4=4) (x : K)
    {v : Fin 18 → K} (hv : v∈treeSpace A 5) :
    ∃ u∈treeSpace A 4, ∀ i, nodes A i=x → u i=v i := by
  rw [treeSpace_coeff_sup ho (q:=5) (by decide)] at hv
  obtain ⟨_,⟨a,rfl⟩,g,hg,rfl⟩ := Submodule.mem_sup.mp hv
  rw [actual_quartic_four_pure_five_clock_step strict ho f4] at hg
  obtain ⟨u,hu,_,⟨w,hw,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hg
  let C : K := ∑ j : Fin 6, a j*x^j.val
  have one : (1 : Fin 18 → K) ∈ treeSpace A 4 := by
    change Φ FiniteRootedTree.leaf A∈_
    exact Φ_mem_treeSpace A _ (by decide)
  refine ⟨C • (1 : Fin 18 → K)+ (u+x • w),
    (treeSpace A 4).add_mem ((treeSpace A 4).smul_mem _ one)
      ((treeSpace A 4).add_mem (zeroSpace_le_treeSpace A 4 hu)
        ((treeSpace A 4).smul_mem _ (zeroSpace_le_treeSpace A 4 hw))),?_⟩
  intro i hi
  have poly : coeffEval A 5 a i=C := by
    simp only [C,coeffEval_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,normTree_clockTree,hi]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.one_apply,mul_one,poly,diag_apply,hi]

/-- The full original grade-nine numerical room is closed under pointwise
multiplication in this quartic-rank-four invariant chart, without any
eigenrow requirement. The comparison uses true size-five lifts on
each clock and an already-paid rooted-sum product, not global polynomial
stage order or a positivity assumption. -/
theorem actual_mul_closed_of_minimum_quartic_four_invariant
    (strict : ∀ i j, i ≤ j → A i j=0) (ho : HasOrder 12 A b)
    (f4 : WidthPureRank A 4=4) (f6 : WidthPureRank A 6=6)
    (nonaligned : firstSeed A b≠0)
    (stable : (annih (treeSpace A 9)).map (diag (nodes A)) ≤ annih (treeSpace A 9)) :
    ∀ u∈treeSpace A 9, ∀ v∈treeSpace A 9, u*v∈treeSpace A 9 := by
  classical
  let E := treeSpace A 9
  let c := nodes A
  have inv : E.map (diag c) ≤ E := by
    have e := annih_map_diag (Submodule.map_le_iff_le_comap.mp stable)
    simpa only [E,c,annih_annih] using e
  have mask : MaskInvariant c E := clock_mask_invariant
    (fun _ hs => inv (Submodule.mem_map_of_mem hs))
  have lift (v : Fin 18 → K) (hv : v∈E) (x : K) :
      ∃ u∈treeSpace A 4, ∀ i, c i=x → u i=v i := by
    obtain ⟨d,hd,de⟩ := actual_minimum_nonaligned_grade_nine_fibre_lift
      strict ho f6 nonaligned x hv
    obtain ⟨u,hu,ue⟩ := actual_quartic_four_tree_five_fibre_lift strict ho f4 x hd
    exact ⟨u,hu,fun i h=>(ue i h).trans (de i h)⟩
  intro u hu v hv
  choose u4 uIn uEq using lift u hu
  choose v4 vIn vEq using lift v hv
  let S : Finset K := Finset.univ.image c
  let part (x : K) : Fin 18→K := blockMask c x (u4 x*v4 x)
  have all (x : K) : part x∈E :=
    mask x _ (treeSpace_mono A (by decide : 4+4 ≤ 9) (treeSpace_mul (uIn x) (vIn x)))
  have total : (∑ x∈S,part x)=u*v := by
    funext i
    rw [Finset.sum_apply,Pi.mul_apply]
    rw [Finset.sum_eq_single (c i)]
    · simp [part,blockMask,uEq _ i rfl,vEq _ i rfl]
    · intro x _ ne
      simp [part,blockMask,ne,Ne.symm ne]
    · intro off
      exact False.elim (off (Finset.mem_image_of_mem c (Finset.mem_univ i)))
  rw [←total]
  exact E.sum_mem (fun x _=>all x)

#print axioms actual_quartic_four_pure_five_clock_step
#print axioms actual_quartic_four_tree_five_fibre_lift
#print axioms actual_mul_closed_of_minimum_quartic_four_invariant

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
