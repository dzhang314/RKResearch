module

public import ERK12WidthEighteenAffineUnrepairedKernel
public import RKClockEigenDrops
public import ERK12WidthEighteenNonalignedClockFibers
public import RKCert.ReviewedNative.GradedProducts

@[expose] public section

/-! # Paid same-clock pure pairings for the unrepaired affine graph -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse FiniteRootedTree Module
open scoped Matrix FiniteRootedTree

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- A true grade-eight clock eigenvector already lies at grade six
under the two exactly measured backward clock escapes. -/
theorem actual_minimum_clock_eigen_grade_eight_in_six
    (strict : ∀ i j, i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (nonaligned : firstSeed A b≠0)
    {v : Fin 18→K} (v8 : v∈treeSpace A 8) {x : K}
    (eigen : diag (nodes A) v=x • v) : v∈treeSpace A 6 := by
  let c := nodes A
  have stages := actual_minimum_nonaligned_clock_tight strict ho f6 nonaligned
  have r6 : WidthTreeRank A 6=13 := by rw [(actual_width_eighteen_frame strict ho).numerical6,f6]
  have oneStep (g : ℕ) : (treeSpace A g).map (diag c)≤treeSpace A (g+1) :=
    Submodule.map_le_iff_le_comap.mpr (diag_treeSpace A g)
  have escape8 : ¬(treeSpace A 8).map (diag c)≤treeSpace A 8 := by
    intro h
    have e : treeSpace A 9=treeSpace A 8 := stages.nine.trans (sup_eq_left.mpr h)
    have r : WidthTreeRank A 9=WidthTreeRank A 8 := congrArg (fun V : Submodule K (Fin 18→K)=>finrank K V) e
    rw [stages.rankNine,stages.rankEight] at r
    omega
  have escape7 : ¬(treeSpace A 7).map (diag c)≤treeSpace A 7 := by
    intro h
    have e : treeSpace A 8=treeSpace A 7 := stages.eight.trans (sup_eq_left.mpr h)
    have r : WidthTreeRank A 8=WidthTreeRank A 7 := congrArg (fun V : Submodule K (Fin 18→K)=>finrank K V) e
    rw [stages.rankEight,stages.rankSeven] at r
    omega
  have rank8 : finrank K (treeSpace A 8)=finrank K (treeSpace A 7)+1 := by
    change WidthTreeRank A 8=WidthTreeRank A 7+1
    rw [stages.rankEight,stages.rankSeven]
  have rank7 : finrank K (treeSpace A 7)=finrank K (treeSpace A 6)+1 := by
    change WidthTreeRank A 7=WidthTreeRank A 6+1
    rw [stages.rankSeven,r6]
  have v7 : v∈treeSpace A 7 := clock_eigen_drops_one_rank
    (treeSpace_mono A (by decide)) (oneStep 7) rank8 escape8 v8 eigen
  exact clock_eigen_drops_one_rank
    (treeSpace_mono A (by decide)) (oneStep 6) rank7 escape7 v7 eigen

/-- Any two distinct retained physical sites at the same abscissa
are separated by a true pure quintic. Otherwise the complete genuine
clock-fibre lift would identify two free literal grade-nine coordinates. -/
theorem actual_width_eighteen_same_clock_pure_quintic_separates
    (floor : OrdinaryElevenNoWidthSixteen K)
    (strict : ∀ i j, i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (no : ¬AlignedOrdinaryTwelveWidthEighteen K)
    {i j : Fin 16} (ij : i≠j) (same : nodes A (pairIn i)=nodes A (pairIn j)) :
    ∃ f∈zeroSpace A 5, f (pairIn i)≠f (pairIn j) := by
  classical
  by_contra! eq
  have seed : firstSeed A b≠0 := fun h=>no ⟨A,b,strict,ho,h⟩
  have low (u : Fin 18→K) (h : u∈treeSpace A 5) : u (pairIn i)=u (pairIn j) := by
    rw [treeSpace_coeff_sup ho (q:=5) (by decide)] at h
    obtain ⟨_,⟨f,rfl⟩,g,hg,rfl⟩ := Submodule.mem_sup.mp h
    have p : coeffEval A 5 f (pairIn i)=coeffEval A 5 f (pairIn j) := by
      simp only [coeffEval_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,normTree_clockTree,same]
    simp only [Pi.add_apply,p,eq g hg]
  obtain ⟨Q,read⟩ := actual_width_eighteen_ninth_prefix_free floor strict ho f6 no
  let v := Q.symm (coordinate (K:=K) i)
  have measure (k : Fin 16) : v.val (pairIn k)=coordinate (K:=K) i k :=
    (read v k).symm.trans (congrFun (Q.apply_symm_apply _) k)
  obtain ⟨u,h,vals⟩ := actual_minimum_nonaligned_grade_nine_fibre_lift strict ho f6 seed
    (nodes A (pairIn i)) v.property
  have q := (vals (pairIn i) rfl).symm.trans ((low u h).trans (vals (pairIn j) same.symm))
  rw [measure,measure] at q
  simp [coordinate,ij.symm] at q

/-- The original signed pairing of an actual unrepaired paid
single-clock vector with any pure quintic is zero. This works even
when the folded tableau does not pay its nonunary size-eleven trees. -/
theorem actual_width_eighteen_affine_kernel_pure_product_zero
    (strict : ∀ i j, i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (nonaligned : firstSeed A b≠0)
    (a d : Fin 16) (θ : K) (choice : Fin 16⊕K)
    (sameClock : nodes A (pairIn a)=nodes A (pairIn d))
    (graph : ∀ v∈treeSpace A 9,
      linearTailCopy (affineReadbackRow a d θ) (affineTailTerminalReadback a d choice)
        (prefixRestrict (pairPrefixBound 16) v)=v)
    (kernel : AffineUnrepairedKernel A (affineReadbackRow a d θ) (affineTailTerminalReadback a d choice))
    (u : Fin 16→K) (paid : row (linearTailPenultAdvance A (affineReadbackRow a d θ)) u=0)
    (x : K) (eig : diag (fun i=>nodes A (pairIn i)) u=x • u)
    (f : Fin 18→K) (hf : f∈zeroSpace A 5) :
    let P := affineReadbackRow a d θ
    let T := affineTailTerminalReadback a d choice
    row b (linearTailCopy P T u*linearTailCopy P T (prefixRestrict (pairPrefixBound 16) f))=0 := by
  let hk := pairPrefixBound 16
  let F : (Fin 18→K) →ₗ[K] (Fin 16→K) := prefixRestrict hk
  let P := affineReadbackRow a d θ
  let T := affineTailTerminalReadback a d choice
  let S := linearTailCopy P T
  let c := nodes A
  have v8 : S u∈treeSpace A 8 := (kernel.graphEight u).mp paid
  have c9 : c∈treeSpace A 9 := by
    have t := Φ_mem_treeSpace A (.leaf ◂ .leaf) (j:=9) (by decide)
    simpa only [Φ,one_mul] using t
  have cCopy : S (F c)=c := graph c c9
  have vEig : diag c (S u)=x • S u := by
    have e := affine_tail_copy_diag_transport a d θ choice c sameClock cCopy id u
    change S (diag (fun i=>c (pairIn i)) u)=diag c (S u) at e
    have scale : S (x • u)=x • S u := by
      have s := affine_tail_copy_diag_transport a d θ choice c sameClock cCopy (fun _=>x) u
      have m {n : ℕ} (w : Fin n→K) : diag (fun _=>x) w=x • w := by
        funext i
        simp only [diag_apply,Pi.smul_apply,smul_eq_mul]
      simpa only [m] using s
    rw [eig,scale] at e
    exact e.symm
  have v6 := actual_minimum_clock_eigen_grade_eight_in_six strict ho f6 nonaligned v8 vEig
  have f9 := treeSpace_mono A (by decide : 5≤9) (zeroSpace_le_treeSpace A 5 hf)
  have fCopy : S (F f)=f := graph f f9
  change row b (S u*S (F f))=0
  rw [fCopy]
  have e := probe_zeroSpace (k:=0) ho (by decide : 0+(5+6)+1≤12)
    (zeroSpace_mul_treeSpace ho (by decide : 6+1≤12) hf v6)
  simpa only [mul_comm (S u) f,probe,pow_zero,mul_one] using LinearMap.mem_ker.mp e

#print axioms actual_minimum_clock_eigen_grade_eight_in_six
#print axioms actual_width_eighteen_same_clock_pure_quintic_separates
#print axioms actual_width_eighteen_affine_kernel_pure_product_zero

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
