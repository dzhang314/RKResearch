module

public import ERK12WidthEighteenAffineParallelData
public import RKClockEigenDrops
public import ERK12WidthEighteenNonalignedClockFibers
public import RKCert.ReviewedNative.GradedProducts

@[expose] public section

/-! # A signed affine pairing rules out the nonexceptional affine chart -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse FiniteRootedTree Module
open scoped Matrix FiniteRootedTree

noncomputable section
variable {K : Type*} [Field K]

private theorem point_read (i : Fin 16) : coordinate (K:=K) i i=1 := by
  classical
  simp [coordinate]

private theorem point_other {i j : Fin 16} (h : j≠i) : coordinate (K:=K) i j=0 := by
  classical
  simp [coordinate,h]

variable [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- In the genuine two-tail affine chart, both nonzero measured moments
allow an affine repair of all nonunary order-eleven conditions. Its
paid parallel pair then contradicts the signed order-twelve pairing
and the existence of all sixteen original grade-nine prefix reads.
The remaining scalar moment-zero cases are not included. -/
theorem actual_width_eighteen_affine_signed_exit
    (floor : OrdinaryElevenNoWidthSixteen K)
    (strict : ∀ i j, i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (no : ¬AlignedOrdinaryTwelveWidthEighteen K)
    {a d : Fin 16} (ad : a<d) (θ : K) (choice : Fin 16⊕K)
    (anchors : ∀ t : FiniteRootedTree, (t.order : ℕ)≤5 →
      Φ t A (pairIn a)=Φ t A (pairIn d))
    (graph : ∀ v∈treeSpace A 9,
      linearTailCopy (affineReadbackRow a d θ) (affineTailTerminalReadback a d choice)
        (prefixRestrict (pairPrefixBound 16) v)=v)
    (mass1 : linearTailFold (affineReadbackRow a d θ) (affineTailTerminalReadback a d choice) b d≠0)
    (mass2 : linearTailFold (affineReadbackRow a d θ) (affineTailTerminalReadback a d choice) b d+
      affineTailQuadraticCoefficient θ choice b≠0) : False := by
  obtain ⟨μ,μnz,strictB,clockB,orderB,gap,pair⟩ :=
    actual_width_eighteen_affine_nonunary_repair floor strict ho f6 no ad θ choice anchors graph mass1 mass2
  let hk := pairPrefixBound 16
  let P := affineReadbackRow a d θ
  let T := affineTailTerminalReadback a d choice
  let S := linearTailCopy P T
  let F : (Fin 18→K) →ₗ[K] (Fin 16→K) := prefixRestrict hk
  let M := affineCoordinateMix a d μ
  let L := M.comp F
  let B := affineConjugate (prefixMatrix A hk) a d μ
  let w := affineConjugateWeights a d μ (linearTailFold P T b)
  let i := pairPenult 14
  let j := Fin.last 15
  let c := nodes A
  let x := c (pairIn i)
  let v : Fin 16→K := w j • coordinate i-w i • coordinate j
  have ij : i≠j := by decide
  have parallel := actual_width_eighteen_affine_parallel_data floor strict ho f6 no
    ad.ne θ choice anchors graph μnz strictB orderB gap
  have originalClock : nodes B=F c := by
    change nodes B=nodes (prefixMatrix A hk) at clockB
    have cF := Φ_prefix strict hk (.leaf ◂ .leaf)
    rw [clockB]
    simpa only [Φ,one_mul] using cF
  have pClock : c (pairIn i)=c (pairIn j) := by
    have s := parallel.same
    rw [originalClock] at s
    exact s
  have anchorClock : c (pairIn a)=c (pairIn d) := by
    simpa only [Φ,one_mul] using anchors (.leaf ◂ .leaf) (by decide)
  have remap : treeSpace B 8=(treeSpace A 8).map L :=
    affine_prefix_treeSpace_image strict hk ad.ne μnz 5 8 anchors (by decide)
  have paidPost : v∈treeSpace B 8 := parallel.balance
  rw [remap] at paidPost
  obtain ⟨u,u8,uV⟩ := paidPost
  have eig : diag (F c) v=x • v := by
    funext k
    simp only [diag_apply,Pi.smul_apply,smul_eq_mul]
    by_cases hi : k=i
    · subst k
      rfl
    · by_cases hj : k=j
      · subst k
        change c (pairIn j)*v j=c (pairIn i)*v j
        rw [pClock]
      · simp only [v,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,point_other hi,point_other hj,mul_zero,sub_self]
  have fu : F u=affineCoordinateMix a d μ⁻¹ v := by
    rw [←uV]
    exact (affineCoordinateMix_inverse_left a d ad.ne μ μnz (F u)).symm
  have preEig : diag (F c) (F u)=x • F u := by
    have t := affine_mix_diag_transport a d μ⁻¹ (F c) anchorClock id v
    change affineCoordinateMix a d μ⁻¹ (diag (F c) v)=
      diag (F c) (affineCoordinateMix a d μ⁻¹ v) at t
    rw [fu,←t,eig,map_smul]
  have c9 : c∈treeSpace A 9 := by
    have e := Φ_mem_treeSpace A (.leaf ◂ .leaf) (j:=9) (by decide)
    simpa only [Φ,one_mul] using e
  have u9 := treeSpace_mono A (by decide : 8≤9) u8
  have copiedU : S (F u)=u := graph _ u9
  have originalEig : diag c u=x • u := by
    have e := affine_tail_copy_diag_transport a d θ choice c anchorClock (graph _ c9) id (F u)
    change S (diag (F c) (F u))=diag c (S (F u)) at e
    have m : S (x • F u)=x • S (F u) := by
      have e := affine_tail_copy_diag_transport a d θ choice c anchorClock (graph _ c9) (fun _=>x) (F u)
      have smulDiag {n : ℕ} (z : Fin n→K) : diag (fun _=>x) z=x • z := by
        funext k
        simp only [diag_apply,Pi.smul_apply,smul_eq_mul]
      simpa only [smulDiag] using e
    rw [preEig,m,copiedU] at e
    exact e.symm
  have nonaligned : firstSeed A b≠0 := fun h=>no ⟨A,b,strict,ho,h⟩
  have stages := actual_minimum_nonaligned_clock_tight strict ho f6 nonaligned
  have r6 : WidthTreeRank A 6=13 := by
    rw [(actual_width_eighteen_frame strict ho).numerical6,f6]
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
  have u7 : u∈treeSpace A 7 := clock_eigen_drops_one_rank
    (treeSpace_mono A (by decide)) (oneStep 7) rank8 escape8 u8 originalEig
  have u6 : u∈treeSpace A 6 := clock_eigen_drops_one_rank
    (treeSpace_mono A (by decide)) (oneStep 6) rank7 escape7 u7 originalEig
  have pointPair (s : Fin 16) (z : Fin 16→K) : row w (coordinate s*z)=w s*z s := by
    rw [mul_comm (coordinate s) z]
    change row w (diag z (coordinate s))=_
    rw [←row_diag,row_coordinate,diag_apply,mul_comm]
  have pure (f : Fin 18→K) (hf : f∈zeroSpace A 5) : L f i=L f j := by
    have e := probe_zeroSpace (k:=0) ho (by decide : 0+(5+6)+1≤12)
      (zeroSpace_mul_treeSpace ho (by decide : 6+1≤12) hf u6)
    have paid : row b (u*f)=0 := by
      have p := LinearMap.mem_ker.mp e
      simpa only [mul_comm u f,probe,pow_zero,mul_one] using p
    have f9 := treeSpace_mono A (by decide : 5≤9) (zeroSpace_le_treeSpace A 5 hf)
    have copiedF : S (F f)=f := graph _ f9
    have q := pair (F u) (F f)
    change row b (S (F u)*S (F f))=row w (L u*L f) at q
    rw [copiedU,copiedF,uV,paid] at q
    have q0 : row w ((w j • coordinate i-w i • coordinate j)*L f)=0 := q.symm
    rw [sub_mul,smul_mul_assoc,smul_mul_assoc,map_sub,map_smul,map_smul,
      smul_eq_mul,smul_eq_mul,pointPair,pointPair] at q0
    have z : w i*w j*(L f i-L f j)=0 := by linear_combination q0
    exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (mul_ne_zero parallel.penultLive parallel.lastLive))
  have polynomial (f : Fin 6→K) {k l : Fin 16} (h : c (pairIn k)=c (pairIn l)) :
      coeffEval A 5 f (pairIn k)=coeffEval A 5 f (pairIn l) := by
    change nodes A (pairIn k)=nodes A (pairIn l) at h
    simp only [coeffEval_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,normTree_clockTree,h]
  have fixed (f : Fin 6→K) : L (coeffEval A 5 f)=F (coeffEval A 5 f) := by
    funext k
    by_cases e : k=d
    · subst k
      change affineCoordinateMix a d μ (F (coeffEval A 5 f)) d=F (coeffEval A 5 f) d
      rw [affineCoordinateMix_at]
      have q : F (coeffEval A 5 f) a=F (coeffEval A 5 f) d := polynomial f anchorClock
      rw [q,sub_self,mul_zero,add_zero]
    · exact affineCoordinateMix_off a d μ _ e
  have low (f : Fin 18→K) (hf : f∈treeSpace A 5) : L f i=L f j := by
    rw [treeSpace_coeff_sup ho (q:=5) (by decide)] at hf
    obtain ⟨_,⟨g,rfl⟩,h,hh,rfl⟩ := Submodule.mem_sup.mp hf
    have pol : F (coeffEval A 5 g) i=F (coeffEval A 5 g) j := polynomial g pClock
    simp only [map_add,Pi.add_apply,fixed,pol,pure h hh]
  have localReads (f g : Fin 18→K) (agree : ∀ k, c k=x → f k=g k)
      (k : Fin 16) (ck : c (pairIn k)=x) : L f k=L g k := by
    by_cases e : k=d
    · subst k
      simp only [L,LinearMap.comp_apply,M,affineCoordinateMix_at,F,prefixRestrict_apply]
      rw [agree _ (anchorClock.trans ck),agree _ ck]
    · simp only [L,LinearMap.comp_apply,M,affineCoordinateMix_off a d μ _ e,F,prefixRestrict_apply,agree _ ck]
  obtain ⟨Q,qRead⟩ := actual_width_eighteen_ninth_prefix_free floor strict ho f6 no
  let z := Q.symm (affineCoordinateMix a d μ⁻¹ (coordinate (K:=K) i))
  have pre : F z.val=affineCoordinateMix a d μ⁻¹ (coordinate (K:=K) i) := by
    funext k
    exact (qRead z k).symm.trans (congrFun (Q.apply_symm_apply _) k)
  have full : L z.val=coordinate i := by
    change affineCoordinateMix a d μ (F z.val)=coordinate i
    rw [pre]
    simpa only [inv_inv] using
      affineCoordinateMix_inverse_left a d ad.ne μ⁻¹ (inv_ne_zero μnz) (coordinate (K:=K) i)
  obtain ⟨f,hf,reads⟩ := actual_minimum_nonaligned_grade_nine_fibre_lift strict ho f6 nonaligned x z.property
  have eq := (localReads f z.val reads i rfl).symm.trans
    ((low f hf).trans (localReads f z.val reads j pClock.symm))
  rw [full,point_read,point_other ij.symm] at eq
  exact one_ne_zero eq

#print axioms actual_width_eighteen_affine_signed_exit

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
