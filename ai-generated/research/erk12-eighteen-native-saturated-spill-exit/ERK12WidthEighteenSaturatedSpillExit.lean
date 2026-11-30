module
public import ERK12WidthEighteenSaturatedSpillPrimitives
public import ERK12WidthEighteenDistinctNewtonExit
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse ERK11BudgetFive ERK12.ProtectedPools
open scoped Matrix BigOperators Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- Any genuine raw-saturated sharp tail forces an original late
pure spill. The five active distinct tail and visible off-endpoint
read have already been excluded; the two surviving witnesses are
a balanced living same-clock contrast or a terminal-compensated
unit-clock read. No all-raw assumption is needed once this genuine
physical saturation is supplied. -/
theorem actual_sharp_saturated_tail_forces_late_spill
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (Q : SharpPaidRetraction A b) {cut : Fin 18} (saturated : SaturatedRawTail Q cut) :
    ActualSharpLateSpill A b cut := by
  let S := sharpRetainedExterior Q cut
  let Y := reflectedClock A
  let h := quadraticSeed A b
  have rawMem (i : Fin 18) (inS : i∈S) (raw : b i=0) : i∈sharpRetainedRawTail Q cut :=
    Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp inS).2,raw⟩
  have readSpill (a : K) (v : Fin 18 → K) (grade : v∈treeSpace A 6)
      (support : ∀ i∉S,v i=0) (only : ∀ i,v i≠0 → Y i=a) (vis : row b v≠0) :
      ActualSharpLateSpill A b cut := by
    by_cases unit : a=0
    · exact actual_sharp_unit_exterior_spill strict ho f6 Q saturated.physical grade support
        (fun i nz=>(only i nz).trans unit) vis
    · exact (actual_sharp_no_localized_retained_exterior strict ho f6 Q saturated.physical
        ⟨a,v,unit,grade,support,only,vis⟩).elim
  by_cases all : ∀ i∈S,h i≠0
  · by_cases distinct : Set.InjOn Y (S : Set (Fin 18))
    · exact (actual_sharp_distinct_active_retained_newton_false strict ho f6 Q
        saturated.physical all distinct).elim
    · simp only [Set.InjOn] at distinct
      push Not at distinct
      obtain ⟨i,iS,j,jS,same,diff⟩ := distinct
      let v := h j • coordinate (K:=K) i-h i • coordinate j
      have hI := all i iS
      have hJ := all j jS
      have grade : v∈treeSpace A 6 := by
        apply (actual_sharp_E6_iff_h_marks strict ho f6 v).mpr
        intro k
        simp only [v,map_sub,map_smul,row_coordinate,smul_eq_mul,reflectedHMark_at]
        change h j*(Y i^k.val*h i)-h i*(Y j^k.val*h j)=0
        rw [same]
        ring
      have support (k) (off : k∉S) : v k=0 := by
        have ki : k≠i := fun eq=>off (eq.symm ▸ iS)
        have kj : k≠j := fun eq=>off (eq.symm ▸ jS)
        simp [v,coordinate,ki,kj]
      have only (k) (nz : v k≠0) : Y k=Y i := by
        by_cases ki : k=i
        · rw [ki]
        · by_cases kj : k=j
          · rw [kj,←same]
          · exact (nz (by simp [v,coordinate,ki,kj])).elim
      by_cases mass : row b v=0
      · have late := sharp_retained_exterior_late Q support
        have origin : v 0=0 := late 0 (Nat.pos_of_ne_zero (fun zero=>
          saturated.physical.nonOrigin (Fin.ext zero)))
        have pure := actual_sharp_anchored_single_clock_pure strict ho grade origin only mass
        have vi : v i=h j := by simp [v,coordinate,diff,Ne.symm diff]
        have vj : v j=-(h i) := by simp [v,coordinate,diff,Ne.symm diff]
        have living : v∉ghostSpace b := by
          intro raw
          have bi : b i=0 := (mul_eq_zero.mp (mem_ghostSpace.mp raw i)).resolve_right
            (fun zero=>hJ (vi.symm.trans zero))
          have bj : b j=0 := (mul_eq_zero.mp (mem_ghostSpace.mp raw j)).resolve_right
            (fun zero=>hI (neg_eq_zero.mp (vj.symm.trans zero)))
          exact diff (saturated.distinct (rawMem i iS bi) (rawMem j jS bj) same)
        refine ⟨v,pure,late,living,fun z=>?_⟩
        rw [clockCharge_single_clock only,mass,ite_self]
      · exact readSpill (Y i) v grade support only mass
  · push Not at all
    obtain ⟨i,iS,silent⟩ := all
    have live : b i≠0 := fun raw=>saturated.active i (rawMem i iS raw) silent
    refine readSpill (Y i) (coordinate (K:=K) i) ?_ ?_ ?_ ?_
    · apply (actual_sharp_E6_iff_h_marks strict ho f6 _).mpr
      intro k
      rw [row_coordinate,reflectedHMark_at,show quadraticSeed A b i=0 from silent,mul_zero]
    · intro k off
      have diff : k≠i := fun same=>off (same.symm ▸ iS)
      simp [coordinate,diff]
    · intro k nz
      by_cases eq : k=i
      · rw [eq]
      · exact (nz (by simp [coordinate,eq])).elim
    · simpa only [row_coordinate] using live

#print axioms actual_sharp_saturated_tail_forces_late_spill

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
