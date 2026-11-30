module
public import ERK12WidthEighteenSixSlice
import Mathlib.Order.Fin.Basic

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch ERK12.ProtectedPools
open scoped Matrix
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}
variable {Q : SharpPaidRetraction A b} {cut : Fin 18}

/-- The five-slot successor slice simply forgets ordinal zero of
the genuine retained six-slot slice; it is not another ordering. -/
def sharpFiveSuccessorEmbed (C : SharpRetainedCut Q.kept cut) : Fin 5↪o Fin 18 :=
  (Fin.succOrderEmb 5).trans (sharpSixEmbed C)

theorem sharpSixEmbed_first (C : SharpRetainedCut Q.kept cut) :
    sharpSixEmbed C 0=cut := by
  let e := sharpSixEmbed C
  have includes : cut∈sliceSlots e := by
    rw [sharpSixEmbed_exact C]
    exact mem_retainedAtOrAfter.mpr ⟨C.kept,le_rfl⟩
  obtain ⟨j,read⟩ := mem_sliceSlots.mp includes
  have a : e 0 ≤ cut := by rw [←read]; exact e.monotone (Fin.zero_le j)
  have b : cut ≤ e 0 := by
    have take : e 0∈sliceSlots e := mem_sliceSlots.mpr ⟨0,rfl⟩
    rw [sharpSixEmbed_exact C] at take
    exact (mem_retainedAtOrAfter.mp take).2
  exact le_antisymm a b

theorem sharpFiveSuccessorEmbed_after (C : SharpRetainedCut Q.kept cut) :
    sliceSlots (sharpFiveSuccessorEmbed C)=retainedAfter Q.kept cut := by
  let e := sharpSixEmbed C
  have first : e 0=cut := sharpSixEmbed_first C
  ext i
  rw [mem_sliceSlots,mem_retainedAfter]
  constructor
  · rintro ⟨j,rfl⟩
    change e j.succ∈Q.kept ∧ cut<e j.succ
    have q : e j.succ∈sliceSlots e := mem_sliceSlots.mpr ⟨j.succ,rfl⟩
    rw [sharpSixEmbed_exact C] at q
    refine ⟨(mem_retainedAtOrAfter.mp q).1,?_⟩
    rw [←first]
    exact e.strictMono (by change 0<j.val+1;omega)
  · rintro ⟨iT,earlier⟩
    have ins : i∈sliceSlots e := by
      rw [sharpSixEmbed_exact C]
      exact mem_retainedAtOrAfter.mpr ⟨iT,earlier.le⟩
    obtain ⟨j,read⟩ := mem_sliceSlots.mp ins
    have notZero : j.val≠0 := by
      intro eq
      have jz : j=(0:Fin 6) := Fin.ext eq
      rw [jz,first] at read
      rw [←read] at earlier
      exact (lt_irrefl cut) earlier
    let m : Fin 5 := ⟨j.val-1,by have :=j.isLt;omega⟩
    have id : m.succ=j := Fin.ext (by change j.val-1+1=j.val;omega)
    refine ⟨m,?_⟩
    change e m.succ=i
    rwa [id]

theorem sharpFiveSuccessorEmbed_exact (C : SharpRetainedCut Q.kept cut) :
    sliceSlots (sharpFiveSuccessorEmbed C)=retainedAtOrAfter Q.kept (sharpSixEmbed C 1) := by
  let e := sharpSixEmbed C
  rw [sharpFiveSuccessorEmbed_after C]
  have first : e 0=cut := sharpSixEmbed_first C
  have next : cut<e 1 := by rw [←first]; exact e.strictMono (by decide)
  ext i
  rw [mem_retainedAfter,mem_retainedAtOrAfter]
  constructor
  · rintro ⟨iT,lt⟩
    have sits : i∈sliceSlots e := by
      rw [sharpSixEmbed_exact C]
      exact mem_retainedAtOrAfter.mpr ⟨iT,lt.le⟩
    obtain ⟨j,read⟩ := mem_sliceSlots.mp sits
    have nz : j.val≠0 := by
      intro eq
      have jz : j=(0:Fin 6) := Fin.ext eq
      rw [jz,first] at read
      rw [←read] at lt
      exact (lt_irrefl cut) lt
    have ord : (1:Fin 6) ≤ j := by change 1 ≤ j.val;omega
    exact ⟨iT,by rw [←read];exact e.monotone ord⟩
  · rintro ⟨iT,iAfter⟩
    exact ⟨iT,next.trans_le iAfter⟩

theorem actual_sharp_five_successor_protected (prot : SharpProtectedSuccessors A b)
    (C : SharpRetainedCut Q.kept cut) :
    sharpFiveSuccessorEmbed C 3=penultimate18 ∧ sharpFiveSuccessorEmbed C 4=Fin.last 17 :=
  actual_sharp_six_embed_protected prot C

#print axioms sharpSixEmbed_first
#print axioms sharpFiveSuccessorEmbed_exact
#print axioms actual_sharp_five_successor_protected

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
