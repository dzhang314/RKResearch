module
public import ERK12WidthEighteenSaturatedPaidTail
public import ERK12WidthEighteenTrueUnitPeer
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse RKCert.Endpoint ERK11BudgetFive ERK12.ProtectedPools
open scoped Matrix BigOperators Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

def sharpRetainedExterior (Q : SharpPaidRetraction A b) (cut : Fin 18) : Finset (Fin 18) :=
  (retainedAtOrAfter Q.kept cut).erase (Fin.last 17)

/-- A genuine grade-six off-endpoint response which uses no original
position outside the retained exterior. The reflected label can
have either sign; only its actual nonzero value is required. -/
def SharpLocalizedExteriorRead (Q : SharpPaidRetraction A b) (cut : Fin 18) : Prop :=
  ∃ (a : K) (v : Fin 18→K),
    a≠0 ∧ v∈treeSpace A 6 ∧ (∀ i∉sharpRetainedExterior Q cut,v i=0) ∧
    (∀ i,v i≠0 → reflectedClock A i=a) ∧ row b v≠0

theorem actual_sharp_retained_exterior_card
    (ha : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (Q : SharpPaidRetraction A b) {cut : Fin 18} (atCut : SharpRetainedCut Q.kept cut) :
    (sharpRetainedExterior Q cut).card=5 := by
  have prot := actual_sharp_protected_successors_native ha ho f6
  have there : Fin.last 17∈retainedAtOrAfter Q.kept cut :=
    mem_retainedAtOrAfter.mpr ⟨Q.living_kept prot.lastLive,Fin.le_last _⟩
  rw [sharpRetainedExterior,Finset.card_erase_of_mem there,retainedAtOrAfter_card atCut.kept,
    atCut.five]

private theorem exterior_off_origin {Q : SharpPaidRetraction A b} {cut : Fin 18}
    (atCut : SharpRetainedCut Q.kept cut) : (0 : Fin 18)∉sharpRetainedExterior Q cut := by
  intro there
  have le := (mem_retainedAtOrAfter.mp (Finset.mem_erase.mp there).2).2
  exact atCut.nonOrigin (le_antisymm le (Fin.zero_le _))

private theorem exterior_end_zero_read
    (ha : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (conditions : NoLivingSpill A b ∨ LiveClockInjective A b)
    (Q : SharpPaidRetraction A b) {cut : Fin 18} (atCut : SharpRetainedCut Q.kept cut)
    {v : Fin 18→K} (grade : v∈treeSpace A 6)
    (support : ∀ i∉sharpRetainedExterior Q cut,v i=0)
    (onlyEnd : ∀ i,v i≠0 → reflectedClock A i=0) :
    row b v=0 := by
  have prot := actual_sharp_protected_successors_native ha ho f6
  have end0 : v (Fin.last 17)=0 :=
    support _ (fun e=>(Finset.mem_erase.mp e).1 rfl)
  rcases conditions with no|dist
  · apply actual_noSpill_no_true_unit_peer ha ho f6 no grade
      (support 0 (exterior_off_origin atCut)) _ end0
    intro i vi
    have read := onlyEnd i vi
    change (1:K)-nodes A i=0 at read
    exact (sub_eq_zero.mp read).symm
  · change (∑ i,b i*v i)=0
    apply Finset.sum_eq_zero
    intro i _
    by_contra nonzero
    obtain ⟨bi,vi⟩ := mul_ne_zero_iff.mp nonzero
    have endY : reflectedClock A (Fin.last 17)=0 := by
      change (1:K)-nodes A (Fin.last 17)=0
      rw [prot.lastUnit,sub_self]
    have same := dist i _ bi prot.lastLive ((onlyEnd i vi).trans endY.symm)
    apply vi
    rwa [same]

/-- Every nonactive or repeated genuine retained exterior supplies
a localized, ordinary-visible original grade-six read. A unit-clock
read is removed by actual terminal compensation (no-spill case) or
by true living-clock injectivity. All that survives structurally
is a nonendpoint visible vector or five distinct active h-sites. -/
theorem actual_sharp_saturated_read_split
    (ha : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (conditions : NoLivingSpill A b ∨ LiveClockInjective A b)
    (Q : SharpPaidRetraction A b) {cut : Fin 18} (saturated : SaturatedRawTail Q cut) :
    ((∀ i∈sharpRetainedExterior Q cut,quadraticSeed A b i≠0) ∧
      Set.InjOn (reflectedClock A) (sharpRetainedExterior Q cut : Set (Fin 18))) ∨
    SharpLocalizedExteriorRead Q cut := by
  let S := sharpRetainedExterior Q cut
  let Y := reflectedClock A
  let h := quadraticSeed A b
  have openRead (a : K) (v : Fin 18→K) (grade : v∈treeSpace A 6)
      (support : ∀ i∉S,v i=0) (localRead : ∀ i,v i≠0 → Y i=a) (read : row b v≠0) :
      SharpLocalizedExteriorRead Q cut := by
    refine ⟨a,v,?_,grade,support,localRead,read⟩
    intro endLabel
    exact read (exterior_end_zero_read ha ho f6 conditions Q saturated.physical grade support
      (fun i vi=>(localRead i vi).trans endLabel))
  have rawMem (i : Fin 18) (inS : i∈S) (raw : b i=0) : i∈sharpRetainedRawTail Q cut :=
    Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp inS).2,raw⟩
  by_cases all : ∀ i∈S,h i≠0
  · by_cases injective : Set.InjOn Y (S : Set (Fin 18))
    · exact Or.inl ⟨all,injective⟩
    · right
      simp only [Set.InjOn] at injective
      push Not at injective
      obtain ⟨i,iS,j,jS,same,diff⟩ := injective
      have hI := all i iS
      have hJ := all j jS
      have nonzero : h j*b i-h i*b j≠0 := by
        by_cases bI : b i=0
        · have bJ : b j≠0 := by
            intro zero
            exact diff (saturated.distinct (rawMem i iS bI) (rawMem j jS zero) same)
          rw [bI,mul_zero,zero_sub,neg_ne_zero]
          exact mul_ne_zero hI bJ
        · by_cases bJ : b j=0
          · rw [bJ,mul_zero,sub_zero]
            exact mul_ne_zero hJ bI
          · rcases conditions with no|distinct
            · intro zero
              apply actual_noSpill_two_live_ratio_distinct ha ho f6 no diff bI bJ same.symm
              apply (div_eq_div_iff bI bJ).mpr
              linear_combination -zero
            · exact (diff (distinct _ _ bI bJ same)).elim
      let v := h j • coordinate (K:=K) i-h i • coordinate (K:=K) j
      refine openRead (Y i) v ?_ ?_ ?_ ?_
      · apply (actual_sharp_E6_iff_h_marks ha ho f6 v).mpr
        intro k
        simp only [v,map_sub,map_smul,row_coordinate,smul_eq_mul,reflectedHMark_at]
        change h j*(Y i^k.val*h i)-h i*(Y j^k.val*h j)=0
        rw [same]
        ring
      · intro k off
        have ki : k≠i := fun e=>off (e.symm ▸ iS)
        have kj : k≠j := fun e=>off (e.symm ▸ jS)
        simp [v,coordinate,ki,kj]
      · intro k nonzeroV
        by_cases ki : k=i
        · rw [ki]
        · by_cases kj : k=j
          · rw [kj,←same]
          · exact (nonzeroV (by simp [v,coordinate,ki,kj])).elim
      · simpa only [v,map_sub,map_smul,row_coordinate,smul_eq_mul] using nonzero
  · right
    push Not at all
    obtain ⟨i,iS,silent⟩ := all
    have live : b i≠0 := fun raw=>saturated.active i (rawMem i iS raw) silent
    refine openRead (Y i) (coordinate (K:=K) i) ?_ ?_ ?_ ?_
    · apply (actual_sharp_E6_iff_h_marks ha ho f6 _).mpr
      intro k
      rw [row_coordinate,reflectedHMark_at,show quadraticSeed A b i=0 from silent,mul_zero]
    · intro k off
      have diff : k≠i := fun eq=>off (eq.symm ▸ iS)
      simp [coordinate,diff]
    · intro k nz
      by_cases eq : k=i
      · rw [eq]
      · exact (nz (by simp [coordinate,eq])).elim
    · simpa only [row_coordinate] using live

#print axioms actual_sharp_retained_exterior_card
#print axioms actual_sharp_saturated_read_split

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
