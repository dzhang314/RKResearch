module

public import ERK12WidthEighteenMinimumStableDelayedHeadFloor
public import ERK12WidthEighteenMinimumStableDelayedMarkerBasics
public import ERK12WidthEighteenMinimumStableOriginUnitCompensation
public import ERK12WidthEighteenAlignedStableSevenRetraction
public import ERK12WidthEighteenMinimumProtectedAligned

@[expose] public section

/-! # Delayed stable raw retraction or genuine living-unit marker by a linear paid retraction -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Polynomial ERK11BudgetFive ERK12.ProtectedPools
open RKCert.Endpoint RKCert.Endpoint.WeightedClock
open scoped Matrix Classical

noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

omit [CharZero K] in
private theorem stable_delayed_retained_cut {Q : SharpPaidRetraction A b}
    (cap : (physicalZeroSites b).card ≤ 7) :
    ∃ cut, SharpRetainedCut Q.kept cut := by
  have total := physical_zero_live_count b
  have count : 11 ≤ (physicalLivingSites b).card := by omega
  have allLive : physicalLivingSites b ⊆ Q.kept :=
    fun _ hello => Q.living_kept (mem_physicalLivingSites.mp hello)
  have budget := Finset.card_le_card allLive
  obtain ⟨r,rQ,five⟩ := exists_retained_cut_of_card Q.kept 5 (by omega)
  refine ⟨r,rQ,five,?_,?_⟩
  · intro equal
    have q : retainedAtOrAfter Q.kept r = Q.kept := by
      ext i
      rw [mem_retainedAtOrAfter,equal]
      simp
    have six := retainedAtOrAfter_card rQ
    rw [q,five] at six
    omega
  · by_contra! later
    have dis : retainedAfter Q.kept r ⊆ retainedAfter Finset.univ penultimate18 := by
      intro i hi
      exact mem_retainedAfter.mpr ⟨Finset.mem_univ _,later.trans_lt (mem_retainedAfter.mp hi).2⟩
    have card : (retainedAfter (Finset.univ : Finset (Fin 18)) penultimate18).card = 1 := by decide
    have bound := Finset.card_le_card dis
    rw [five,card] at bound
    omega

/-- An original late numerical column whose living part is paid
and at unit only. Its raw part is not claimed to be clock-one. -/
structure MinimumStableRetainedUnitMarker (A : Matrix (Fin 18) (Fin 18) K) (b : Fin 18→K)
    (Q : SharpPaidRetraction A b) (cut : Fin 18) (T : Fin 18→K) : Prop where
  grade : T∈treeSpace A 6
  late : ∀ i∉retainedAtOrAfter Q.kept cut,T i=0
  livingUnit : ∀ i,b i≠0 → nodes A i≠1 → T i=0
  mass : row b T≠0

theorem actual_minimum_stable_retained_unit_marker_model
    (strict : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b)
    {Q : SharpPaidRetraction A b} {cut : Fin 18} (C : SharpRetainedCut Q.kept cut)
    {T : Fin 18→K} (M : MinimumStableRetainedUnitMarker A b Q cut T) :
    T-(42*row b T)•unitSixModel A∈zeroSpace A 6 := by
  have anchor : T 0=0 := M.late 0 (fun h=>C.nonOrigin
    (le_antisymm (mem_retainedAtOrAfter.mp h).2 (Fin.zero_le _)))
  exact actual_living_unit_clock_marker_model strict ho M.grade anchor M.livingUnit

private theorem stable_delayed_local_kernel_data (Q : SharpPaidRetraction A b)
    {cut : Fin 18} {v : Fin 18→K} (zero : sharpRetainedTailProject Q cut v=0) :
    v∈ghostSpace b ∧ (∀ i∉sharpRetainedRawTail Q cut,v i=0) ∧
      ∀ L : K[X],row (weightedEval (reflectedClock A) (quadraticSeed A b) L) v=0 := by
  obtain ⟨support,pool⟩ := (latestClockProjection_zero_iff
    (sharpRetainedRawTail Q cut) (reflectedClock A) (quadraticSeed A b) v).mp zero
  have raw : v∈ghostSpace b := mem_ghostSpace.mpr (fun i=>by
    by_cases bi : b i=0
    · rw [bi,zero_mul]
    · rw [support i (fun hi=>bi (mem_sharpRetainedRawTail.mp hi).2.2),mul_zero])
  refine ⟨raw,support,?_⟩
  intro L
  rw [row_weightedEval_eq_clock_pool_sum]
  exact Finset.sum_eq_zero (fun x _=>by rw [pool x,zero_mul])

private theorem stable_delayed_local_kernel_pure
    (strict : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b)
    {t : Fin 18} (D : MinimumAlignedDelayed A b t) {ρ : Fin 18→K}
    (split : annih (treeSpace A 6)=back A b 4⊔K∙ρ) (ρt : ρ t≠0)
    (same : (zeroSpace A 5⊓ghostSpace b : Submodule K (Fin 18→K))=zeroSpace A 6⊓ghostSpace b)
    (Q : SharpPaidRetraction A b) {cut : Fin 18} (C : SharpRetainedCut Q.kept cut)
    {v : Fin 18→K} (zero : sharpRetainedTailProject Q cut v=0) (pay : row ρ v=0) :
    v∈(zeroSpace A 5⊓ghostSpace b : Submodule K (Fin 18→K)) := by
  obtain ⟨raw,support,bank⟩ := stable_delayed_local_kernel_data Q zero
  have grade := minimum_origin_balanced_compensate_E6 D split ρt bank
  rw [pay,zero_div,zero_smul,sub_zero] at grade
  have anchor : v 0=0 := support _ (fun h=>C.nonOrigin
    (le_antisymm (mem_sharpRetainedRawTail.mp h).2.1 (Fin.zero_le _)))
  rw [same]
  exact Submodule.mem_inf.mpr ⟨actual_raw_anchored_E6_is_pure strict ho raw anchor grade,raw⟩

private theorem stable_delayed_local_kernel_advance
    (strict : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b)
    {U : Submodule K (Fin 18→K)} {w : Fin 18→K}
    (H : MinimumLiveHead A 2 U w) (rawCore : U≤ghostSpace b)
    (many : 5≤(weightedSites (nodes A) (diag b w)).card)
    (same : (zeroSpace A 5⊓ghostSpace b : Submodule K (Fin 18→K))=zeroSpace A 6⊓ghostSpace b)
    (Q : SharpPaidRetraction A b) (old : StableSevenRetractionKernel Q)
    {cut : Fin 18} (C : SharpRetainedCut Q.kept cut) {v : Fin 18→K}
    (v4 : v∈(zeroSpace A 5⊓ghostSpace b : Submodule K (Fin 18→K)))
    (zero : sharpRetainedTailProject Q cut v=0) :
    sharpRetainedTailProject Q cut (Q.project (mat A v))=0 := by
  let u := Q.project (mat A v)
  have a6 : mat A v∈zeroSpace A 6 := mat_zeroSpace ho 5 (by decide) (Submodule.mem_inf.mp v4).1
  have pure : u∈zeroSpace A 6 := (paid_retraction_membership_iff
    (fun x hx=>zeroSpace_mono A (by decide : 5≤6) (Submodule.mem_inf.mp (old x hx)).1)
    (mat A v)).mpr a6
  have data := (stable_delayed_local_kernel_data Q zero).2.1
  have start : LateAt cut.val v := by
    intro i hi
    apply data i
    intro there
    have cmp : (cut:ℕ) ≤ i.val := (mem_sharpRetainedRawTail.mp there).2.1
    omega
  have support (i : Fin 18) (off : i∉retainedAfter Q.kept cut) : u i=0 := by
    by_cases kept : i∈Q.kept
    · have le : i≤cut := le_of_not_gt (fun later=>off (mem_retainedAfter.mpr ⟨kept,later⟩))
      apply Q.chronological
      intro j ji
      apply (start.mat strict) j
      have vj : (j:ℕ)≤cut.val := ji.trans le
      omega
    · exact Q.support _ _ kept
  have raw : u∈ghostSpace b := minimum_stable_delayed_pure_five_support_raw ho H rawCore many
    pure C.five.le support
  have mem : u∈(zeroSpace A 5⊓ghostSpace b : Submodule K (Fin 18→K)) := by
    rw [same]
    exact Submodule.mem_inf.mpr ⟨pure,raw⟩
  have pool := minimum_stable_delayed_raw_pure_h_pools ho same mem
  apply (latestClockProjection_zero_iff
    (sharpRetainedRawTail Q cut) (reflectedClock A) (quadraticSeed A b) u).mpr
  refine ⟨fun i off=>?_,pool⟩
  by_cases bi : b i=0
  · apply support
    intro yes
    obtain ⟨kept,lt⟩ := mem_retainedAfter.mp yes
    exact off (mem_sharpRetainedRawTail.mpr ⟨kept,lt.le,bi⟩)
  · exact (mul_eq_zero.mp (mem_ghostSpace.mp raw i)).resolve_left bi

/-- Either an actual retained raw kernel yields a late grade-six
unit marker with nonzero original ordinary mass, or its genuine
F5-paid local raw retraction may be saturated. No origin or
weighted-terminal-head assumption enters this construction. -/
theorem actual_minimum_stable_delayed_retraction_or_unit_marker
    (strict : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (k6 : WidthGhostRank A b 6=3)
    {t : Fin 18} (last : LastActive b t) (D : MinimumAlignedDelayed A b t)
    {U : Submodule K (Fin 18→K)} {w : Fin 18→K}
    (H : MinimumLiveHead A 2 U w) (rawCore : U≤ghostSpace b)
    (same : (zeroSpace A 5⊓ghostSpace b : Submodule K (Fin 18→K))=zeroSpace A 6⊓ghostSpace b)
    {ρ : Fin 18→K} (split : annih (treeSpace A 6)=back A b 4⊔K∙ρ) (ρt : ρ t≠0) :
    (∃ Q : SharpPaidRetraction A b,StableSevenRetractionKernel Q ∧
      ∃ cut : Fin 18,SharpRetainedCut Q.kept cut ∧
      ∃ T : Fin 18→K,MinimumStableRetainedUnitMarker A b Q cut T) ∨
    (∃ Q : SharpPaidRetraction A b,StableSevenRetractionKernel Q ∧
      ∃ cut,SaturatedRawTail Q cut) := by
  classical
  by_cases yes : ∃ Q : SharpPaidRetraction A b,StableSevenRetractionKernel Q ∧
      ∃ cut : Fin 18,SharpRetainedCut Q.kept cut ∧
      ∃ T : Fin 18→K,MinimumStableRetainedUnitMarker A b Q cut T
  · exact Or.inl yes
  right
  have P := actual_minimum_protected_aligned strict ho last D
  have many := actual_minimum_stable_delayed_head_clock_floor ho f6 k6 D H rawCore
  have start : ∃ n : ℕ,∃ Q : SharpPaidRetraction A b,
      StableSevenRetractionKernel Q ∧ Q.kept.card=n := by
    let Q : SharpPaidRetraction A b := PhysicalPaidRetraction.identity _ _ _ _
    refine ⟨Q.kept.card,Q,?_,rfl⟩
    intro v z
    change v=0 at z
    rw [z]
    exact Submodule.zero_mem _
  obtain ⟨Q,old,minimal⟩ := Nat.find_spec start
  obtain ⟨r,C⟩ := stable_delayed_retained_cut (Q:=Q)
    (actual_minimum_stable_raw_high_census strict ho f6 same).1
  have tKept : t∈retainedAtOrAfter Q.kept r := by
    rw [P.lastPhysical]
    exact mem_retainedAtOrAfter.mpr ⟨Q.living_kept P.lastLive,Fin.le_last _⟩
  have kill (v : Fin 18→K) (zero : sharpRetainedTailProject Q r v=0) :
      row ρ v=0 := by
    by_contra live
    apply yes
    obtain ⟨raw,support,bank⟩ := stable_delayed_local_kernel_data Q zero
    let z := v-(row ρ v/ρ t)•coordinate (K:=K) t
    refine ⟨Q,old,r,C,z,⟨minimum_origin_balanced_compensate_E6 D split ρt bank,?_,?_,?_⟩⟩
    · intro i off
      have ne : i≠t := by intro e; subst i; exact off tKept
      have vi := support i (fun h=>off (mem_retainedAtOrAfter.mpr
        ⟨(mem_sharpRetainedRawTail.mp h).1,(mem_sharpRetainedRawTail.mp h).2.1⟩))
      simp [z,coordinate,ne,vi]
    · intro i bi off
      have vi := (mul_eq_zero.mp (mem_ghostSpace.mp raw i)).resolve_left bi
      have ne : i≠t := fun e=>off (e.symm ▸ D.terminalUnit)
      simp [z,coordinate,ne,vi]
    · have rawmass : row b v=0 := by
        simp only [row_apply,dotProduct]
        exact Finset.sum_eq_zero (fun i _=>mem_ghostSpace.mp raw i)
      rw [show z=v-(row ρ v/ρ t)•coordinate t from rfl,map_sub,map_smul,row_coordinate,
        rawmass,smul_eq_mul,zero_sub,neg_ne_zero]
      exact mul_ne_zero (div_ne_zero live ρt) last.live
  let S := sharpRetainedRawTail Q r
  have inc : S⊆Q.kept := fun _ h=>(mem_sharpRetainedRawTail.mp h).1
  have raw : ∀ i∈S,b i=0 := fun _ h=>(mem_sharpRetainedRawTail.mp h).2.2
  have trueKernel {v : Fin 18→K} (zero : sharpRetainedTailProject Q r v=0) :=
    stable_delayed_local_kernel_pure strict ho D split ρt same Q C zero (kill v zero)
  have advance (v : Fin 18→K) (_ : ∀ i∉Q.kept,v i=0)
      (zero : sharpRetainedTailProject Q r v=0) :
      sharpRetainedTailProject Q r (Q.project (mat A v))=0 :=
    stable_delayed_local_kernel_advance strict ho H rawCore many same Q old C (trueKernel zero) zero
  have bot : (sharpRetainedTailProject Q r).ker=⊥ := by
    by_contra nontrivial
    let New := Q.fold S inc raw advance
    have smaller : New.kept.card<Q.kept.card := Q.next_kept_decreases inc nontrivial
    have inheritQ : StableSevenRetractionKernel New := by
      intro v zero
      have lift : Q.project v∈(zeroSpace A 5⊓ghostSpace b : Submodule K (Fin 18→K)) :=
        trueKernel zero
      exact (paid_retraction_membership_iff old v).mp lift
    have lower := Nat.find_min' start
      (show ∃ P : SharpPaidRetraction A b,StableSevenRetractionKernel P ∧
        P.kept.card=New.kept.card from ⟨New,inheritQ,rfl⟩)
    omega
  refine ⟨Q,old,r,⟨C,?_,?_⟩⟩
  · intro i hi
    have h := selected_is_latest_of_trivial_projection_kernel bot hi
    exact (mem_localActiveFibre.mp (latestClockRep_member h)).2.2
  · intro i hi j hj sameClock
    have h := selected_is_latest_of_trivial_projection_kernel bot hi
    have g := selected_is_latest_of_trivial_projection_kernel bot hj
    rw [sameClock,g] at h
    exact (Option.some.inj h).symm

#print axioms actual_minimum_stable_retained_unit_marker_model
#print axioms actual_minimum_stable_delayed_retraction_or_unit_marker

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
