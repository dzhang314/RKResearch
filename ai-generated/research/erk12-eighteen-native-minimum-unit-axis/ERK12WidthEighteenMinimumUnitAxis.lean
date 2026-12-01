module
public import ERK12WidthEighteenMinimumNumericalSpread
public import ERK12WidthEighteenTerminalModel
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

def minimumUnitDeltaLowCoeff (i : Fin 7) : Int :=
  match i.val with
  | 0 => 0
  | 1 => 1
  | 2 => -21
  | 3 => 140
  | 4 => -420
  | 5 => 630
  | _ => -462

omit [CharZero K] in
theorem actual_unitSix_clock_delta_split :
    diag (nodes A) (unitSixModel A)-unitSixModel A=
      (132:K) • normTree A (clockTree 7)+
        coeffEval A 6 (fun j=>(minimumUnitDeltaLowCoeff j:K)) := by
  funext i
  simp only [Pi.sub_apply,diag_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    coeffEval_apply,normTree_clockTree,Finset.sum_apply,Fin.sum_univ_succ,Fin.val_succ,Fin.val_zero]
  norm_num [minimumUnitDeltaLowCoeff,unitSixCoeff]
  ring

/-- In the actual minimum chart with stable F6, an individual
living unit-clock axis cannot be paid at grade six. Its actual
unit model would otherwise put the genuinely new seventh
clock power inside E6. The coordinate need not be assumed
to be literal physical stage 18. -/
theorem actual_minimum_stable_F6_living_unit_axis_not_E6
    (strict : ∀ i k,i ≤ k → A i k=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6)
    (stable : (zeroSpace A 6).map (diag (nodes A))≤zeroSpace A 6)
    {t : Fin 18} (one : nodes A t=1) (live : b t≠0) :
    coordinate (K:=K) t∉treeSpace A 6 := by
  intro actual
  let T := coordinate (K:=K) t
  let C := diag (nodes A)
  let M := unitSixModel A
  let beta := (42:K)*b t
  let F := zeroSpace A 6
  let E := treeSpace A 6
  have paid : T-beta • M∈F := by
    have only (i : Fin 18) (off : nodes A i≠1) : T i=0 := by
      have neq : i≠t := fun e=>off (e ▸ one)
      simp [T,coordinate,neq]
    have h := actual_unit_clock_marker_model strict ho actual only
    rw [row_coordinate] at h
    exact h
  have cT : C T=T := by
    funext i
    change nodes A i*T i=T i
    by_cases eq : i=t
    · rw [eq,one,one_mul]
    · simp [T,coordinate,eq]
  have higher : C (T-beta • M)∈F := stable (Submodule.mem_map_of_mem paid)
  have v := F.sub_mem higher paid
  have eq : C (T-beta • M)-(T-beta • M)=(-beta) • (C M-M) := by
    simp only [map_sub,map_smul,cT,smul_sub,neg_smul]
    abel
  rw [eq] at v
  have bn : -beta≠0 := neg_ne_zero.mpr (mul_ne_zero (by norm_num) live)
  have delta : C M-M∈F := (F.smul_mem_iff_of_isUnit (isUnit_iff_ne_zero.mpr bn)).mp v
  have inE := zeroSpace_le_treeSpace A 6 delta
  change diag (nodes A) (unitSixModel A)-unitSixModel A∈E at inE
  rw [actual_unitSix_clock_delta_split] at inE
  have cut := E.sub_mem inE (coeffEval_mem_treeSpace A 6 (fun j=>(minimumUnitDeltaLowCoeff j:K)))
  rw [add_sub_cancel_right] at cut
  have top : normTree A (clockTree 7)∈E :=
    (E.smul_mem_iff_of_isUnit (isUnit_iff_ne_zero.mpr (by norm_num : (132:K)≠0))).mp cut
  obtain ⟨same,full⟩ := actual_minimum_stable_F6_numerical_spread strict ho f6 stable
  rw [same,sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr top)] at full
  change WidthTreeRank A 6=14 at full
  rw [(actual_width_eighteen_frame strict ho).numerical6,f6] at full
  omega

#print axioms actual_unitSix_clock_delta_split
#print axioms actual_minimum_stable_F6_living_unit_axis_not_E6

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
