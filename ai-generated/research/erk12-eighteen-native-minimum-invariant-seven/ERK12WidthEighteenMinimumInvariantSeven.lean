module
public import ERK12WidthEighteenMinimumForwardFrame

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.OneEscape
open scoped Matrix BigOperators
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- On true grade-seven pure numerical columns read from nominal
degree six, the top scalar coefficient alone is injective. This uses
the literal origin and five paid Cauchy moments, not a fictitious
grade-seven scalar separation. -/
theorem actual_grade_seven_nominal_six_top_detects
    (strict : ∀ i k,i ≤ k → A i k=0) (ho : HasOrder 12 A b)
    {a : Fin 7 → K} (pure : coeffEval A 6 a ∈ zeroSpace A 7)
    (top : a (Fin.last 6)=0) : a=0 := by
  have origin : a 0=0 := by
    have h := LinearMap.mem_ker.mp (origin_zeroSpace strict 7 pure)
    change coeffEval A 6 a 0=0 at h
    rwa [coeffEval_origin strict] at h
  let A5 (j : Fin 5) := a j.succ.castSucc
  have payment (i : Fin 5) : (∑ j : Fin 5,A5 j/((i.val+j.val+2:ℕ):K))=0 := by
    have deg : i.val+6+1≤12 := by have := i.isLt; omega
    have grade : i.val+7+1≤12 := by have := i.isLt; omega
    have paid := probe_coeffEval ho deg a
    rw [probe_zeroSpace ho grade pure] at paid
    symm at paid
    rw [Fin.sum_univ_castSucc,top,zero_div,add_zero,Fin.sum_univ_succ] at paid
    simpa only [A5,Fin.castSucc_zero,origin,Fin.val_castSucc,Fin.val_succ,
      zero_div,zero_add,Nat.add_assoc] using paid
  have van := moments_detect ho (n:=5) (d:=2) (by decide) (by decide)
    (fun i j=>by have := i.isLt; have := j.isLt; omega) A5 payment
  funext j
  refine Fin.lastCases ?_ (fun j=>?_) j
  · exact top
  · refine Fin.cases ?_ (fun i=>?_) j
    · exact origin
    · exact van i

/-- The actual intersection (F_7cap P_6(c)) has at most one
dimension under ordinary order twelve. -/
theorem actual_grade_seven_nominal_six_intersection_le_one
    (strict : ∀ i k,i ≤ k → A i k=0) (ho : HasOrder 12 A b) :
    finrank K (zeroSpace A 7 ⊓ LinearMap.range (coeffEval A 6) : Submodule K (Fin 18→K))≤1 := by
  let F := coeffEval A 6
  let T := zeroSpace A 7
  let H := T.comap F
  let L : H→ₗ[K] K := (LinearMap.proj (Fin.last 6) : (Fin 7→K)→ₗ[K] K).comp H.subtype
  have ini : Function.Injective L := by
    apply (LinearMap.ker_eq_bot.mp ?_)
    apply bot_unique
    intro a ha
    rw [Submodule.mem_bot]
    apply Subtype.ext
    change (a:Fin 7→K)=0
    have e : a.val (Fin.last 6)=0 := LinearMap.mem_ker.mp ha
    exact actual_grade_seven_nominal_six_top_detects strict ho a.property e
  have dim := LinearMap.finrank_le_finrank_of_injective ini
  rw [Module.finrank_self] at dim
  have inc : (T ⊓ F.range : Submodule K (Fin 18→K))≤H.map F := by
    intro v hv
    obtain ⟨paid,⟨a,rfl⟩⟩ := Submodule.mem_inf.mp hv
    exact Submodule.mem_map_of_mem (show a∈H from paid)
  exact ((Submodule.finrank_mono inc).trans (Submodule.finrank_map_le _ _)).trans dim

/-- Stable minimum pure sextic forces numerical grade-seven rank
fifteen, pure rank nine, and the actual minimum reverse capacity.
The genuine terminal is selected from original weights. -/
theorem actual_minimum_invariant_F6_seven_ranks
    (strict : ∀ i k,i ≤ k → A i k=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6)
    (clock : (zeroSpace A 6).map (diag (nodes A))≤zeroSpace A 6) :
    WidthTreeRank A 7=15 ∧ WidthPureRank A 7=9 ∧
      ∃ t : Fin 18, LastActive b t ∧ firstSeed A b=0 ∧ nodes A t=1 ∧
        MeasuredReverseCapacity A b 7 3 := by
  let P := LinearMap.range (coeffEval A 6)
  have upper := backward_count strict ho 7 3 (by decide)
  have pure := actual_minimum_clock_stable_F6_gains_three strict ho f6 clock
  have inj : Function.Injective (coeffEval A 6) := by
    apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    intro a ha
    rw [Submodule.mem_bot]
    apply explicit_coeff_separated strict ho (by decide)
    rw [LinearMap.mem_ker.mp ha]
    exact (zeroSpace A 6).zero_mem
  have dimP : finrank K P=7 := by
    rw [show P=LinearMap.range (coeffEval A 6) from rfl,
      LinearMap.finrank_range_of_inj inj,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  have pin : P≤treeSpace A 7 := by
    have incl : P≤treeSpace A 6 := by
      rw [treeSpace_coeff_sup ho (q:=6) (by decide)]
      exact le_sup_left
    exact incl.trans (treeSpace_mono A (by decide : 6≤7))
  have gain := Submodule.finrank_mono (sup_le (zeroSpace_le_treeSpace A 7) pin)
  have split := Submodule.finrank_sup_add_finrank_inf_eq (zeroSpace A 7) P
  have small := actual_grade_seven_nominal_six_intersection_le_one strict ho
  change finrank K (zeroSpace A 7 ⊓ P : Submodule K (Fin 18→K))≤1 at small
  change WidthTreeRank A 7+finrank K (back A b 0)+3≤18 at upper
  change finrank K (zeroSpace A 7 ⊔ P : Submodule K (Fin 18→K))≤WidthTreeRank A 7 at gain
  change finrank K (zeroSpace A 7 ⊔ P : Submodule K (Fin 18→K))+
    finrank K (zeroSpace A 7 ⊓ P : Submodule K (Fin 18→K))= WidthPureRank A 7+finrank K P at split
  have e : WidthTreeRank A 7=15 := by omega
  obtain ⟨t,ht⟩ := exists_lastActive ho (by decide)
  have cap : 18≤WidthTreeRank A 7+3 := by rw [e]
  obtain ⟨seed,unit,_,_⟩ := reverse_capacity_terminal strict ho (j:=7) (n:=3) (by decide) cap ht
  have exactCap := reverse_capacity_paid_measured strict ho (j:=7) (n:=3) (by decide)
    (by
      change 18≤WidthTreeRank A 7+finrank K (back A b 0)+3
      rw [first_dim_zero seed,e])
  exact ⟨e,by omega,t,ht,seed,unit,exactCap⟩

#print axioms actual_grade_seven_nominal_six_top_detects
#print axioms actual_grade_seven_nominal_six_intersection_le_one
#print axioms actual_minimum_invariant_F6_seven_ranks
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
