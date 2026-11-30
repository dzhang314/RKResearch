module
public import ERK12PhysicalPaidExtension
public import ERK12WidthEighteenSixSlice
public import ERK12WidthEighteenSaturatedRead
import Mathlib.Order.Fin.Basic

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse ERK11BudgetFive ERK12.ProtectedPools
open scoped Matrix
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}
variable {Q : SharpPaidRetraction A b} {cut : Fin 18}

def sharpFiveExteriorEmbed (C : SharpRetainedCut Q.kept cut) : Fin 5↪o Fin 18 :=
  Fin.castSuccOrderEmb.trans (sharpSixEmbed C)

theorem sharpFiveExteriorEmbed_exact (prot : SharpProtectedSuccessors A b)
    (C : SharpRetainedCut Q.kept cut) :
    sliceSlots (sharpFiveExteriorEmbed C)=sharpRetainedExterior Q cut := by
  let e := sharpSixEmbed C
  have last : e 5=Fin.last 17 := (actual_sharp_six_embed_protected prot C).2
  ext i
  rw [mem_sliceSlots,sharpRetainedExterior,Finset.mem_erase,←sharpSixEmbed_exact C,mem_sliceSlots]
  constructor
  · rintro ⟨j,rfl⟩
    change e j.castSucc≠Fin.last 17 ∧ ∃ k,e k=e j.castSucc
    refine ⟨?_,j.castSucc,rfl⟩
    rw [←last]
    intro eq
    have impossible := congrArg Fin.val (e.injective eq)
    have jsmall := j.isLt
    change j.val=5 at impossible
    omega
  · rintro ⟨off,⟨j,hj⟩⟩
    have lt : j.val<5 := by
      have jt := j.isLt
      by_contra! bad
      have eq : j=(5:Fin 6) := Fin.ext (by change j.val=5;omega)
      rw [eq,last] at hj
      exact off hj.symm
    let l : Fin 5 := ⟨j.val,lt⟩
    refine ⟨l,?_⟩
    change e l.castSucc=i
    have eq : l.castSucc=j := Fin.ext rfl
    rwa [eq]

/-- A true original nonzero grade-six vector supported on the
five genuine retained exterior rows. The construction simply
uses that the four exact original h tests cannot separate five
literal coordinates. No existence of a shortened rooted method,
and no ordinary weight or clock sign, is used. -/
theorem actual_sharp_newton_nonzero_exterior_seed
    (ha : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (C : SharpRetainedCut Q.kept cut) :
    ∃ v∈treeSpace A 6,v≠0 ∧ ∀ i∉sharpRetainedExterior Q cut,v i=0 := by
  let read : (Fin 18→K)→ₗ[K] (Fin 4→K) := LinearMap.pi fun j : Fin 4=>
    row (reflectedHMark A b j.val)
  obtain ⟨v,nz,support,zero⟩ :=
    exists_nonzero_supported_balance (sharpFiveExteriorEmbed C) read (by decide)
  have prot := actual_sharp_protected_successors_native ha ho f6
  rw [sharpFiveExteriorEmbed_exact prot C] at support
  refine ⟨v,(actual_sharp_E6_iff_h_marks ha ho f6 v).mpr ?_,nz,support⟩
  intro j
  exact congrFun zero j

#print axioms sharpFiveExteriorEmbed_exact
#print axioms actual_sharp_newton_nonzero_exterior_seed

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
