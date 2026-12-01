module
public import ERK12WidthEighteenQZeroSpreadEarlyLiving
public import ERK12WidthEighteenQZeroR3MarkedChronology

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.OneEscape ERK11BudgetFive
open ERK12.CardinalPair ERK12.ProtectedPools
open scoped Matrix Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- With delayed numerator zero, an actual early nonzero nonmodel
head detector must spend a distinct active original raw h-clock.
A completely dormant raw fibre clears by the exact anchored core. -/
theorem actual_qzero_nonzero_foreign_mark_uses_raw_h_clock
    (strict : ∀ i j,i ≤ j → A i j=0)
    {cut : Fin 18} {g η w : Fin 18 → K} {α a : K}
    (core : g∈sharpRawAnchoredBalanced A b) (late : LateAt cut.val η)
    (Qzero : unitSixModel A=sharpNormalizedTerminal b+g+α • η)
    (a0 : a≠0) (off : originalLobattoClockD a≠0)
    (active : ¬blockMatch (nodes A) w (sharpRawAnchoredBalanced A b) a cut.val) :
    1-a∈sharpRawHClockSites A b := by
  by_contra absent
  let c := nodes A
  let h := quadraticSeed A b
  let v : Fin 18 → K := fun i=>if i < cut ∧ c i=a then w i else 0
  have constant := actual_qzero_nonmodel_constant_matches core late Qzero a0 off
  have bi (i : Fin 18) (pre : i < cut) (same : c i=a) : b i=0 := by
    by_contra live
    have read : ¬blockMatch c 1 (sharpRawAnchoredBalanced A b) (c i) cut.val :=
      sharp_living_prefix_constant_visible pre live
    rw [same] at read
    exact read constant
  have hi (i : Fin 18) (pre : i < cut) (same : c i=a) : h i=0 := by
    by_contra live
    apply absent
    refine Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,bi i pre same,live⟩,?_⟩
    change (1:K)-c i=1-a
    rw [same]
  have raw : v∈ghostSpace b := mem_ghostSpace.mpr (fun i=>by
    by_cases used : i < cut ∧ c i=a
    · change b i*(if i < cut ∧ c i=a then w i else 0)=0
      rw [bi i used.1 used.2,zero_mul]
    · simp [v,used])
  have c0 : c 0=0 := by
    change (∑ j,A 0 j*(1:K))=0
    exact Finset.sum_eq_zero (fun j _=>by rw [strict 0 j (Fin.zero_le j),zero_mul])
  have origin : v 0=0 := by
    simp [v,c0,Ne.symm a0]
  have pools (x : K) : clockCharge h (reflectedClock A) v x=0 := by
    rw [clockCharge,row_apply,dotProduct]
    apply Finset.sum_eq_zero
    intro i _
    by_cases seen : i < cut ∧ c i=a
    · rw [hi i seen.1 seen.2,zero_mul]
    · have vn : v i=0 := if_neg seen
      simp [clockPart,vn]
  exact active ⟨v,mem_sharpRawAnchoredBalanced.mpr ⟨⟨raw,origin⟩,pools⟩,
    fun i pre same=>if_pos ⟨pre,same⟩⟩

/-- The actual independent nonmodel opening marks cost at most
the active raw h-clock count, plus a separate possible numeric
origin mark. In the visible chart this bound uses the exact
physical raw mask, not a quotient clock count. -/
theorem actual_qzero_nonmodel_marks_le_raw_h_plus_one
    (strict : ∀ i j,i ≤ j → A i j=0)
    {cut base : Fin 18} (le : base≤cut)
    {g η w : Fin 18 → K} {α : K} (core : g∈sharpRawAnchoredBalanced A b)
    (late : LateAt cut.val η)
    (Qzero : unitSixModel A=sharpNormalizedTerminal b+g+α • η)
    (M : Finset K) (model : ∀ a : K,a∈M ↔ originalLobattoClockD a=0) :
    (sharpNonmodelMarked A b w M base).card≤(sharpRawHClockSites A b).card+1 := by
  let S := sharpNonmodelMarked A b w M base
  let R := S.erase 0
  let z : K→K := fun x=>1-x
  have inj : Function.Injective z := by
    intro a d e
    change (1:K)-a=1-d at e
    have ee := congrArg (fun u : K=>1-u) e
    simpa only [sub_sub_cancel] using ee
  have inc : R.image z⊆sharpRawHClockSites A b := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨a0,mark⟩ := Finset.mem_erase.mp ha
    obtain ⟨foreign,loud⟩ := mem_sharpNonmodelMarked.mp mark
    exact actual_qzero_nonzero_foreign_mark_uses_raw_h_clock strict core late Qzero a0
      (fun D=>foreign ((model a).mpr D))
      (fun clear=>loud (blockMatch_of_earlier_prefix le clear))
  have bound := Finset.card_le_card inc
  rw [Finset.card_image_of_injective R inj] at bound
  change S.card≤_
  change (S.erase 0).card≤_ at bound
  by_cases at0 : (0:K)∈S
  · rw [Finset.card_erase_of_mem at0] at bound
    omega
  · rw [Finset.erase_eq_of_notMem at0] at bound
    omega

#print axioms actual_qzero_nonzero_foreign_mark_uses_raw_h_clock
#print axioms actual_qzero_nonmodel_marks_le_raw_h_plus_one

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
