module
public import ERK12WidthEighteenMinimumLiteralRawLivingDual
public import ERK12WidthEighteenOriginalThirdLivingLateBudget
public import ERK12WidthEighteenMinimumNonalignedTight

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K]

private theorem invariant_dual_advances {s : ℕ} {c : Fin s→K}
    {U V : Submodule K (Fin s→K)} (inside : U≤annih V)
    (stable : U.map (diag c)≤U) :
    U≤annih (V⊔V.map (diag c)) := by
  intro w hw
  apply mem_annih.mpr
  intro u hu
  obtain ⟨v,hv,_,⟨p,hp,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hu
  have cut : row (diag c w) p=0 :=
    mem_annih.mp (inside (stable (Submodule.mem_map_of_mem hw))) _ hp
  rw [row_diag] at cut
  rw [map_add,mem_annih.mp (inside hw) _ hv,cut,zero_add]

variable [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- In nonalignment all three clock-tight advances preserve the
actual equality of the origin read and a living row at clock zero.
The original raw F6 is anchored at origin and vanishes at the
living row; the ordinary scalar part agrees because both clocks
are zero. -/
theorem actual_entirely_raw_tight_nine_origin_living_zero_agree
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (raw : zeroSpace A 6≤ghostSpace b) (N : MinimumNonalignedClockTight A b)
    {j : Fin 18} (live : b j≠0) (j0 : nodes A j=0)
    {v : Fin 18→K} (hv : v∈treeSpace A 9) :
    v 0=v j := by
  let difference : (Fin 18→K)→ₗ[K] K :=
    (LinearMap.proj (R:=K) (φ:=fun _ : Fin 18=>K) (0:Fin 18)) -
      (LinearMap.proj (R:=K) (φ:=fun _ : Fin 18=>K) j)
  let Q : Submodule K (Fin 18→K) := LinearMap.ker difference
  have c0 : nodes A 0=0 := by
    simp [nodes,Matrix.mulVec,dotProduct,fun i=>strict 0 i (Fin.zero_le i)]
  have coeff (a : Fin 7→K) : coeffEval A 6 a 0=coeffEval A 6 a j := by
    simp only [coeffEval_apply,Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [normTree_clockTree A k.val]
    simp only [Pi.smul_apply,c0,j0]
  have e6 : treeSpace A 6≤Q := by
    intro u hu
    rw [treeSpace_coeff_sup ho (by decide : 7≤12)] at hu
    obtain ⟨_,⟨a,rfl⟩,p,hp,rfl⟩ := Submodule.mem_sup.mp hu
    change _∈LinearMap.ker difference
    apply LinearMap.mem_ker.mpr
    change (coeffEval A 6 a 0+p 0)-(coeffEval A 6 a j+p j)=0
    have p0 : p 0=0 := LinearMap.mem_ker.mp (origin_zeroSpace strict 6 hp)
    have pj := (mul_eq_zero.mp (mem_ghostSpace.mp (raw hp) j)).resolve_left live
    rw [p0,pj,add_zero,add_zero,coeff a,sub_self]
  have shift (u : Fin 18→K) : diag (nodes A) u∈Q := by
    change _∈LinearMap.ker difference
    apply LinearMap.mem_ker.mpr
    change diag (nodes A) u 0-diag (nodes A) u j=0
    simp only [diag_apply,c0,j0,zero_mul,sub_zero]
  have advance (V : Submodule K (Fin 18→K)) (included : V≤Q) :
      V⊔V.map (diag (nodes A))≤Q := by
    apply sup_le included
    rintro _ ⟨u,_,rfl⟩
    exact shift u
  have e7 : treeSpace A 7≤Q := by
    rw [N.seven]
    exact advance (treeSpace A 6) e6
  have e8 : treeSpace A 8≤Q := by
    rw [N.eight]
    exact advance (treeSpace A 7) e7
  have e9 : treeSpace A 9≤Q := by
    rw [N.nine]
    exact advance (treeSpace A 8) e8
  have hasRead : v∈LinearMap.ker difference := e9 hv
  have r := LinearMap.mem_ker.mp hasRead
  change v 0-v j=0 at r
  exact sub_eq_zero.mp r

/-- Exact eight internal raw zeros, a literal live E6 axis,
and an entirely raw F6 force the original first residual zero.
An origin-living tableau has too much invariant living dual;
an origin-raw tableau would instead acquire a forbidden physical
origin axis at grade nine. -/
theorem actual_minimum_literal_entire_raw_eight_alignment
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) {t : Fin 18} (last : LastActive b t)
    (axis : coordinate (K:=K) t∈treeSpace A 6) (raw : zeroSpace A 6≤ghostSpace b)
    (eight : ((physicalZeroSites b).erase 0).card=8) :
    firstSeed A b=0 := by
  classical
  by_contra nonaligned
  let L := minimumLiteralLivingDual A b
  have N := actual_minimum_nonaligned_clock_tight strict ho f6 nonaligned
  have stable : L.map (diag (nodes A))≤L :=
    actual_minimum_literal_raw_living_dual_clock_invariant strict ho f6 last axis raw
  have low : L≤annih (treeSpace A 6) := inf_le_left
  have c7 : L≤annih (treeSpace A 7) := by
    rw [N.seven]
    exact invariant_dual_advances low stable
  have c8 : L≤annih (treeSpace A 8) := by
    rw [N.eight]
    exact invariant_dual_advances c7 stable
  have c9 : L≤annih (treeSpace A 9) := by
    rw [N.nine]
    exact invariant_dual_advances c8 stable
  have late := finrank_annih (treeSpace A 9)
  rw [Fintype.card_fin] at late
  change WidthTreeRank A 9+finrank K (annih (treeSpace A 9))=18 at late
  rw [N.rankNine] at late
  have dim := actual_minimum_literal_raw_living_dual_rank strict ho f6 last axis raw
  change finrank K L+(physicalZeroSites b).card=11 at dim
  have cap := Submodule.finrank_mono c9
  by_cases origin : b 0=0
  · have count : (physicalZeroSites b).card=9 := by
      rw [Finset.card_erase_of_mem (mem_physicalZeroSites.mpr origin)] at eight
      omega
    have exactDim : finrank K (annih (treeSpace A 9))≤finrank K L := by omega
    have eq : L=annih (treeSpace A 9) :=
      Submodule.eq_of_le_of_finrank_le c9 exactDim
    have axis0 : coordinate (K:=K) (0:Fin 18)∈treeSpace A 9 := by
      apply coordinate_mem_of_annih_zero
      intro w hw
      rw [←eq] at hw
      change w∈(annih (treeSpace A 6)⊓ghostSpace (ghostIndicator b) :
        Submodule K (Fin 18→K)) at hw
      exact ghost_indicator_kernel_zero_on_raw (Submodule.mem_inf.mp hw).2 origin
    have grid := actual_minimum_literal_axis_entire_raw_exact_grid strict ho f6 last axis raw
    have zeroScore : (0:K)∈originalOffUnitSignedScores A b := (grid.2 0).mpr (Or.inl rfl)
    obtain ⟨j,live,c0⟩ := original_offunit_signed_score_living_witness zeroScore
    have jn : j≠0 := by
      intro isOrigin
      subst j
      exact live origin
    have read := actual_entirely_raw_tight_nine_origin_living_zero_agree
      strict ho raw N live c0 axis0
    simp [coordinate,jn] at read
  · have miss : (0:Fin 18)∉physicalZeroSites b :=
      fun mem=>origin (mem_physicalZeroSites.mp mem)
    rw [Finset.erase_eq_of_notMem miss] at eight
    omega

#print axioms actual_entirely_raw_tight_nine_origin_living_zero_agree
#print axioms actual_minimum_literal_entire_raw_eight_alignment

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
