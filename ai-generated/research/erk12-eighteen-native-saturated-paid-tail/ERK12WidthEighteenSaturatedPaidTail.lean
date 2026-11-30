module
public import ERK12WidthEighteenRetainedSharpStep

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse ERK11BudgetFive ERK12.ProtectedPools
open scoped Matrix Classical
noncomputable section
variable {K : Type*} [Field K]

/-- Trivial projection kernel forces *every* selected physical
row to be its own true representative. It precludes both silent
rows and separate selected peers at one clock. -/
theorem selected_is_latest_of_trivial_projection_kernel {s : ℕ}
    {c h : Fin s→K} {S : Finset (Fin s)}
    (bot : (latestClockProjection S c h).ker=⊥) {i : Fin s} (selected : i∈S) :
    latestClockRep S c h (c i)=some i := by
  classical
  by_contra missing
  let v : Fin s→K := Pi.single i 1
  let p := latestClockProjection S c h
  have gone : p v i=0 := by
    change latestClockProjection S c h v i=0
    rw [latestClockProjection_at,ite_eq_left selected,ite_eq_right missing]
  have d : v-p v∈p.ker := by
    change p (v-p v)=0
    rw [map_sub,latestClockProjection_idempotent,sub_self]
  change v-p v∈(latestClockProjection S c h).ker at d
  rw [bot,Submodule.mem_bot,sub_eq_zero] at d
  have e := congrFun d i
  rw [gone] at e
  simp [v] at e

variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K} [CharZero K]

structure SaturatedRawTail (Q : SharpPaidRetraction A b) (cut : Fin 18) : Prop where
  physical : SharpRetainedCut Q.kept cut
  active : ∀ i∈sharpRetainedRawTail Q cut,quadraticSeed A b i≠0
  distinct : Set.InjOn (reflectedClock A) (sharpRetainedRawTail Q cut : Set (Fin 18))

/-- The genuine sharp quotient can be iterated to saturation with
no erased original coordinate before the measured last-six window.
After this iteration there are no silent retentions or duplicated
active raw peers in the tail. All living stages, original chronology
and the transported word identities persist by the finite retraction.

This does not assert that the surviving five exterior clocks are
all active and distinct: living-silent and living repeats remain
genuine cases for the paid suffix argument. -/
theorem actual_sharp_saturated_paid_tail
    (ha : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (conditions : NoLivingSpill A b ∨ LiveClockInjective A b) :
    ∃ Q : SharpPaidRetraction A b, Q.TailDeletionsOnly ∧
      ∃ cut, SaturatedRawTail Q cut ∧
        (∀ i : Fin 18,i<cut → i∈Q.kept) := by
  classical
  have start : ∃ n:ℕ,∃ Q : SharpPaidRetraction A b,Q.TailDeletionsOnly ∧ Q.kept.card=n := by
    let I : SharpPaidRetraction A b := PhysicalPaidRetraction.identity _ _ _ _
    exact ⟨I.kept.card,I,PhysicalPaidRetraction.identity_tailDeletionsOnly,rfl⟩
  obtain ⟨Q,tidy,minimal⟩ := Nat.find_spec start
  obtain ⟨r,cut⟩ := actual_sharp_retained_cut_exists ha ho f6 Q
  have six : (retainedAtOrAfter Q.kept r).card=6 := by
    rw [retainedAtOrAfter_card cut.kept,cut.five]
  let S := sharpRetainedRawTail Q r
  have fromCut : S⊆retainedAtOrAfter Q.kept r := Finset.filter_subset _ _
  have inc : S⊆Q.kept := fun _ hi=>(mem_retainedAtOrAfter.mp (fromCut hi)).1
  have raw : ∀ i∈S,b i=0 := fun _ hi=>(mem_sharpRetainedRawTail.mp hi).2.2
  have stable (v : Fin 18→K) (_ : ∀ i∉Q.kept,v i=0)
      (kill : sharpRetainedTailProject Q r v=0) :
      sharpRetainedTailProject Q r (Q.project (mat A v))=0 :=
    actual_sharp_retained_kernel_stable ha ho f6 conditions Q cut kill
  have bot : (sharpRetainedTailProject Q r).ker=⊥ := by
    by_contra nontrivial
    let J := Q.fold S inc raw stable
    have smaller : J.kept.card<Q.kept.card :=
      Q.next_kept_decreases inc nontrivial
    have eligible : J.TailDeletionsOnly :=
      Q.tailDeletionsOnly_fold tidy six.le S fromCut raw stable
    have least := Nat.find_min' start
      (show ∃ V : SharpPaidRetraction A b,V.TailDeletionsOnly ∧ V.kept.card=J.kept.card from
        ⟨J,eligible,rfl⟩)
    omega
  refine ⟨Q,tidy,r,⟨cut,?_,?_⟩,fun i hi=>Q.no_earlier_original_removal tidy six hi⟩
  · intro i iS
    have keep := selected_is_latest_of_trivial_projection_kernel bot iS
    exact (mem_localActiveFibre.mp (latestClockRep_member keep)).2.2
  · intro i iS j jS eq
    have ki := selected_is_latest_of_trivial_projection_kernel bot iS
    have kj := selected_is_latest_of_trivial_projection_kernel bot jS
    rw [eq,kj] at ki
    exact (Option.some.inj ki).symm

#print axioms selected_is_latest_of_trivial_projection_kernel
#print axioms actual_sharp_saturated_paid_tail

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
