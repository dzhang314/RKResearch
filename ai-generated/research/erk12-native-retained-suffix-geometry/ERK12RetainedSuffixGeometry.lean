module
public import ERK12PhysicalPaidRetraction
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Fin

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.ProtectedPools

open RKResearch ERK11BudgetFive
open scoped Matrix
noncomputable section

variable {s : ℕ}

def retainedAfter (T : Finset (Fin s)) (cut : Fin s) : Finset (Fin s) :=
  T.filter fun j=>cut < j

def retainedAtOrAfter (T : Finset (Fin s)) (cut : Fin s) : Finset (Fin s) :=
  T.filter fun j=>cut ≤ j

theorem mem_retainedAfter {T : Finset (Fin s)} {cut i : Fin s} :
    i∈retainedAfter T cut ↔ i∈T ∧ cut < i := by simp [retainedAfter]

theorem mem_retainedAtOrAfter {T : Finset (Fin s)} {cut i : Fin s} :
    i∈retainedAtOrAfter T cut ↔ i∈T ∧ cut ≤ i := by simp [retainedAtOrAfter]

theorem retainedAtOrAfter_card {T : Finset (Fin s)} {cut : Fin s} (there : cut∈T) :
    (retainedAtOrAfter T cut).card=(retainedAfter T cut).card+1 := by
  have e : retainedAtOrAfter T cut=insert cut (retainedAfter T cut) := by
    ext j
    rw [mem_retainedAtOrAfter,Finset.mem_insert,mem_retainedAfter,le_iff_eq_or_lt]
    constructor
    · rintro ⟨jT,e|lt⟩
      · exact Or.inl e.symm
      · exact Or.inr ⟨jT,lt⟩
    · rintro (e|⟨jT,lt⟩)
      · exact ⟨e.symm ▸ there,Or.inl e.symm⟩
      · exact ⟨jT,Or.inr lt⟩
  rw [e,Finset.card_insert_of_notMem (fun h=>(lt_irrefl cut) (mem_retainedAfter.mp h).2)]

/-- Choose the literal physical position with exactly l surviving
positions after it. The preceding ordinal is not an artificial time
index; it is an existing coordinate of the original tableau. -/
theorem exists_retained_cut_of_card (T : Finset (Fin s)) (l : ℕ) (room : l<T.card) :
    ∃ i∈T,(retainedAfter T i).card=l := by
  let e := T.orderIsoOfFin (rfl : T.card=T.card)
  let i : Fin T.card := ⟨T.card-(l+1),by omega⟩
  let f := T.orderEmbOfFin (rfl : T.card=T.card)
  let cut := f i
  have cutIn : cut∈T := T.orderEmbOfFin_mem rfl i
  have sets : (Finset.Ioi i).map f.toEmbedding=retainedAfter T cut := by
    ext j
    rw [Finset.mem_map,mem_retainedAfter]
    constructor
    · rintro ⟨k,hk,rfl⟩
      have lt : i<k := Finset.mem_Ioi.mp hk
      exact ⟨T.orderEmbOfFin_mem rfl k,f.strictMono lt⟩
    · rintro ⟨jT,gt⟩
      let j' : ↥T := ⟨j,jT⟩
      let k := e.symm j'
      have eq : e k=j' := e.apply_symm_apply _
      have read : f k=j := congrArg Subtype.val eq
      have tk : i<k := by
        apply lt_of_not_ge
        intro ge
        have le : f k ≤ f i := f.monotone ge
        rw [read] at le
        exact (not_le_of_gt gt) le
      exact ⟨k,Finset.mem_Ioi.mpr tk,read⟩
  refine ⟨cut,cutIn,?_⟩
  rw [←sets,Finset.card_map,Fin.card_Ioi]
  dsimp [i]
  omega

variable {K : Type*} [Field K]
variable {A : Matrix (Fin s) (Fin s) K} {b c h : Fin s→K}

/-- Earlier physical rows are never erased. More precisely, at most
five final retained positions can be at or after any erased original
position. This strong version is maintained when the cut shifts. -/
def PhysicalPaidRetraction.TailDeletionsOnly (Q : PhysicalPaidRetraction A b c h) : Prop :=
  ∀ i∉Q.kept,(retainedAtOrAfter Q.kept i).card≤5

theorem PhysicalPaidRetraction.identity_tailDeletionsOnly :
    (PhysicalPaidRetraction.identity A b c h).TailDeletionsOnly := by
  intro i notKept
  exact (notKept (Finset.mem_univ i)).elim

theorem PhysicalPaidRetraction.tailDeletionsOnly_fold (Q : PhysicalPaidRetraction A b c h)
    (previous : Q.TailDeletionsOnly) {cut : Fin s}
    (size : (retainedAtOrAfter Q.kept cut).card≤6)
    (S : Finset (Fin s)) (fromCut : S⊆retainedAtOrAfter Q.kept cut)
    (raw : ∀ i∈S,b i=0)
    (localAdvance : ∀ v, (∀ i∉Q.kept,v i=0) → latestClockProjection S c h v=0 →
      latestClockProjection S c h (Q.project (mat A v))=0) :
    (Q.fold S (fun _ hi=>(mem_retainedAtOrAfter.mp (fromCut hi)).1) raw
      localAdvance).TailDeletionsOnly := by
  change ∀ i∉Q.nextKept S,(retainedAtOrAfter (Q.nextKept S) i).card≤5
  intro i absent
  have inc : retainedAtOrAfter (Q.nextKept S) i⊆retainedAtOrAfter Q.kept i := by
    intro j hj
    obtain ⟨kept,ge⟩ := mem_retainedAtOrAfter.mp hj
    exact mem_retainedAtOrAfter.mpr ⟨(Finset.mem_inter.mp kept).1,ge⟩
  by_cases old : i∈Q.kept
  · have chose : i∈S := by
      by_contra off
      exact absent (Finset.mem_inter.mpr ⟨old,mem_latestRetainedRows.mpr (Or.inl off)⟩)
    have ge := (mem_retainedAtOrAfter.mp (fromCut chose)).2
    have bound : (retainedAtOrAfter Q.kept i).card≤6 := by
      apply (Finset.card_le_card ?_).trans size
      intro j hj
      obtain ⟨jT,ij⟩ := mem_retainedAtOrAfter.mp hj
      exact mem_retainedAtOrAfter.mpr ⟨jT,ge.trans ij⟩
    have pass : retainedAtOrAfter (Q.nextKept S) i⊆(retainedAtOrAfter Q.kept i).erase i := by
      intro j hj
      have ne : j≠i := fun eq=>absent (eq ▸ (mem_retainedAtOrAfter.mp hj).1)
      exact Finset.mem_erase.mpr ⟨ne,inc hj⟩
    have less := Finset.card_le_card pass
    rw [Finset.card_erase_of_mem (mem_retainedAtOrAfter.mpr ⟨old,le_rfl⟩)] at less
    omega
  · exact (Finset.card_le_card inc).trans (previous i old)

/-- When the retained tail has six slots, every original coordinate
strictly earlier than its first retained slot is still present. -/
theorem PhysicalPaidRetraction.no_earlier_original_removal (Q : PhysicalPaidRetraction A b c h)
    (tidy : Q.TailDeletionsOnly) {cut : Fin s}
    (tailSix : (retainedAtOrAfter Q.kept cut).card=6) {i : Fin s} (earlier : i<cut) :
    i∈Q.kept := by
  by_contra! absent
  have lim := tidy i absent
  have inc : retainedAtOrAfter Q.kept cut⊆retainedAtOrAfter Q.kept i := by
    intro j atCut
    obtain ⟨jT,cj⟩ := mem_retainedAtOrAfter.mp atCut
    exact mem_retainedAtOrAfter.mpr ⟨jT,earlier.le.trans cj⟩
  have six := Finset.card_le_card inc
  omega

#print axioms exists_retained_cut_of_card
#print axioms PhysicalPaidRetraction.tailDeletionsOnly_fold
#print axioms PhysicalPaidRetraction.no_earlier_original_removal

end
end RKResearch.Certified.Graded.ERK12.ProtectedPools
end
