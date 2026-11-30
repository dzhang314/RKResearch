module
public import ERK12RetainedSuffixGeometry
public import ERK12WidthEighteenSignedLivingFloor
public import ERK12WidthEighteenRetainedPaidPools

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse ERK11BudgetFive ERK12.ProtectedPools
open scoped Matrix BigOperators Classical
noncomputable section
variable {K : Type*} [Field K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

abbrev SharpPaidRetraction (A : Matrix (Fin 18) (Fin 18) K) (b : Fin 18→K) :=
  PhysicalPaidRetraction A b (reflectedClock A) (quadraticSeed A b)

structure SharpRetainedCut (T : Finset (Fin 18)) (cut : Fin 18) : Prop where
  kept : cut∈T
  five : (retainedAfter T cut).card=5
  nonOrigin : cut≠0
  beforePen : cut<penultimate18

def sharpRetainedRawTail (Q : SharpPaidRetraction A b) (cut : Fin 18) : Finset (Fin 18) :=
  (retainedAtOrAfter Q.kept cut).filter (fun i=>b i=0)

theorem mem_sharpRetainedRawTail {Q : SharpPaidRetraction A b} {cut i : Fin 18} :
    i∈sharpRetainedRawTail Q cut ↔ i∈Q.kept ∧ cut ≤ i ∧ b i=0 := by
  simp only [sharpRetainedRawTail,Finset.mem_filter,mem_retainedAtOrAfter,and_assoc]

abbrev sharpRetainedTailProject (Q : SharpPaidRetraction A b) (cut : Fin 18) :=
  latestClockProjection (sharpRetainedRawTail Q cut) (reflectedClock A) (quadraticSeed A b)

variable [CharZero K]

/-- The next current cut is a genuine original position. The signed
floor and protected rows ensure it is not original origin and both
protected living successors are strictly after it. -/
theorem actual_sharp_retained_cut_exists
    (ha : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (Q : SharpPaidRetraction A b) : ∃ cut,SharpRetainedCut Q.kept cut := by
  have full := actual_sharp_seven_living_retained ha ho f6 Q.kept (fun _ hi=>Q.living_kept hi)
  obtain ⟨r,rT,five⟩ := exists_retained_cut_of_card Q.kept 5 (by omega)
  refine ⟨r,rT,five,?_,?_⟩
  · intro zero
    have idT : retainedAtOrAfter Q.kept r=Q.kept := by
      ext i
      rw [mem_retainedAtOrAfter,zero]
      simp
    have six := retainedAtOrAfter_card rT
    rw [idT,five] at six
    omega
  · by_contra! gg
    have sub : retainedAfter Q.kept r⊆retainedAfter Finset.univ penultimate18 := by
      intro i hi
      exact mem_retainedAfter.mpr ⟨Finset.mem_univ _,gg.trans_lt (mem_retainedAfter.mp hi).2⟩
    have card : (retainedAfter (Finset.univ : Finset (Fin 18)) penultimate18).card=1 := by decide
    have z := Finset.card_le_card sub
    rw [five,card] at z
    omega

/-- Every vector in the next local raw kernel is genuine original
grade-six pure, rather than merely a vector of a shortened tableau. -/
theorem actual_sharp_retained_kernel_pure
    (ha : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (Q : SharpPaidRetraction A b) {cut : Fin 18} (atCut : SharpRetainedCut Q.kept cut)
    {v : Fin 18→K} (kill : sharpRetainedTailProject Q cut v=0) :
    v∈zeroSpace A 6 := by
  obtain ⟨support,pool⟩ := (latestClockProjection_zero_iff
    (sharpRetainedRawTail Q cut) (reflectedClock A) (quadraticSeed A b) v).mp kill
  have raw : v∈ghostSpace b := by
    apply mem_ghostSpace.mpr
    intro i
    by_cases live : b i=0
    · rw [live,zero_mul]
    · rw [support i (fun inn=>live (mem_sharpRetainedRawTail.mp inn).2.2),mul_zero]
  apply (actual_sharp_anchored_H6_iff_h_marks ha ho f6 raw).mpr
  refine ⟨support 0 (fun inn=>?_),fun k=>?_⟩
  · have le := (mem_sharpRetainedRawTail.mp inn).2.1
    exact atCut.nonOrigin (le_antisymm le (Fin.zero_le _))
  · rw [sharp_h_mark_eq_clockMoment,allPoolMoment_grouped]
    exact Finset.sum_eq_zero (fun z _=>by rw [pool z,zero_mul])

/-- The transported advance of any local-kernel vector is supported
on the genuine five subsequent retained positions. Both of its
separate signed pools vanish, without assuming its living part is
zero. This last distinction is what permits later spill detection. -/
theorem actual_sharp_retained_kernel_paid
    (ha : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (Q : SharpPaidRetraction A b) {cut : Fin 18} (atCut : SharpRetainedCut Q.kept cut)
    {v : Fin 18→K} (kill : sharpRetainedTailProject Q cut v=0) :
    (∀ i∉retainedAfter Q.kept cut,Q.project (mat A v) i=0) ∧
    (∀ z,clockCharge b (reflectedClock A) (Q.project (mat A v)) z=0) ∧
    (∀ z,clockCharge (quadraticSeed A b) (reflectedClock A) (Q.project (mat A v)) z=0) := by
  have prot := actual_sharp_protected_successors_native ha ho f6
  have pure := actual_sharp_retained_kernel_pure ha ho f6 Q atCut kill
  have inside := ((latestClockProjection_zero_iff
    (sharpRetainedRawTail Q cut) (reflectedClock A) (quadraticSeed A b) v).mp kill).1
  have start : LateAt cut.val v := by
    intro j before
    apply inside j
    intro hj
    have le : (cut:ℕ)≤(j:ℕ) := (mem_sharpRetainedRawTail.mp hj).2.1
    omega
  have allow (i : Fin 18) (outside : i∉retainedAfter Q.kept cut) :
      Q.project (mat A v) i=0 := by
    by_cases iQ : i∈Q.kept
    · have ic : i ≤ cut := le_of_not_gt (fun h=>outside (mem_retainedAfter.mpr ⟨iQ,h⟩))
      apply Q.chronological
      intro j ji
      apply (start.mat ha) j
      have le : (j:ℕ)≤(cut:ℕ) := ji.trans ic
      omega
    · exact Q.support _ _ iQ
  have pp : penultimate18∈retainedAfter Q.kept cut :=
    mem_retainedAfter.mpr ⟨Q.living_kept prot.penLive,atCut.beforePen⟩
  have pl : Fin.last 17∈retainedAfter Q.kept cut :=
    mem_retainedAfter.mpr ⟨Q.living_kept prot.lastLive,atCut.beforePen.trans (by decide)⟩
  exact ⟨allow,actual_sharp_retained_successor_pools ha ho f6 pure
    (Q.weight _) (Q.pool _) _ atCut.five.le allow pp pl⟩

/-- If the original chart rules out a living part with both separate
pools zero, this exact shifted latest-clock mask can be folded.
Only the original coefficients, and the already-descended advance,
occur in the conclusion. -/
theorem actual_sharp_retained_kernel_stable
    (ha : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (conditions : NoLivingSpill A b ∨ LiveClockInjective A b)
    (Q : SharpPaidRetraction A b) {cut : Fin 18} (atCut : SharpRetainedCut Q.kept cut)
    {v : Fin 18→K} (kill : sharpRetainedTailProject Q cut v=0) :
    sharpRetainedTailProject Q cut (Q.project (mat A v))=0 := by
  let w := Q.project (mat A v)
  obtain ⟨support,bPool,hPool⟩ := actual_sharp_retained_kernel_paid ha ho f6 Q atCut kill
  have raw : w∈ghostSpace b := by
    rcases conditions with no|dist
    · exact actual_noSpill_joint_pool_kernel ha ho f6 no bPool hPool
    · exact actual_distinct_living_pool_kernel dist bPool
  apply (latestClockProjection_zero_iff
    (sharpRetainedRawTail Q cut) (reflectedClock A) (quadraticSeed A b) w).mpr
  refine ⟨fun i absent=>?_,hPool⟩
  by_cases live : b i=0
  · apply support
    intro inAfter
    obtain ⟨iT,gt⟩ := mem_retainedAfter.mp inAfter
    exact absent (mem_sharpRetainedRawTail.mpr ⟨iT,gt.le,live⟩)
  · exact (mul_eq_zero.mp ((mem_ghostSpace.mp raw) i)).resolve_left live

#print axioms actual_sharp_retained_cut_exists
#print axioms actual_sharp_retained_kernel_pure
#print axioms actual_sharp_retained_kernel_paid
#print axioms actual_sharp_retained_kernel_stable

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
