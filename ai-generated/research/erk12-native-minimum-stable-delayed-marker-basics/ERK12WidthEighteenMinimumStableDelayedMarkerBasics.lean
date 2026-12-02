module

public import ERK12WidthEighteenMinimumAlignedDelayed
public import ERK12WidthEighteenMinimumResidualRawStrata
public import ERK12WidthEighteenTerminalModel
public import ERK12ProtectedClockPools

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Stable raw pool transport and actual living-unit marker models -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.Endpoint.WeightedClock
open ERK11PaidPrefix ERK11BudgetFive ERK12.ProtectedPools
open scoped Matrix Classical BigOperators

noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- The delayed frame supplies a terminal-reading dual whether or not
any actual weighted pure quintic itself reads the terminal. -/
theorem minimum_stable_delayed_exists_terminal_dual
    {t : Fin 18} (D : MinimumAlignedDelayed A b t) :
    ∃ ρ : Fin 18 → K, ρ∈annih (treeSpace A 6) ∧ ρ t≠0 ∧
      annih (treeSpace A 6)=back A b 4⊔K∙ρ := by
  let W := annih (treeSpace A 6)
  let B := back A b 4
  have allRank : finrank K (treeSpace A 6)+finrank K W=18 := by
    have e := finrank_annih (treeSpace A 6)
    rwa [Fintype.card_fin] at e
  have stages := D.measured.stageCount
  have five : finrank K W=5 := by omega
  have four : finrank K B=4 := (D.measured.flagExact 4 (by decide)).1
  have term : ∃ ρ∈W,ρ t≠0 := by
    by_contra! zero
    have inc : W≤B := by
      intro v hv
      change v∈back A b 4
      rw [D.measured.backFull]
      exact mem_zeroAt.mpr ⟨hv,zero v hv⟩
    have cap := Submodule.finrank_mono inc
    omega
  obtain ⟨ρ,mem,nonzero⟩ := term
  refine ⟨ρ,mem,nonzero,?_⟩
  change W=B⊔K∙ρ
  apply le_antisymm
  · intro v vW
    let a := v t/ρ t
    have spent : v-a•ρ∈B := by
      change v-a•ρ∈back A b 4
      rw [D.measured.backFull]
      refine mem_zeroAt.mpr ⟨W.sub_mem vW (W.smul_mem _ mem),?_⟩
      simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,a,div_mul_cancel₀ _ nonzero,sub_self]
    exact Submodule.mem_sup.mpr ⟨v-a•ρ,spent,a•ρ,
      Submodule.mem_span_singleton.mpr ⟨a,rfl⟩,sub_add_cancel _ _⟩
  · apply sup_le
    · intro v hv
      change v∈back A b 4 at hv
      rw [D.measured.backFull] at hv
      exact (mem_zeroAt.mp hv).1
    · exact (Submodule.span_singleton_le_iff_mem _ _).mpr mem

/-- Raw quintic stability as true original subspaces makes every
individual h pool of a pure raw vector vanish, even if there are
four or more raw active clocks. The whole invariant raw space
provides all repeated clock multiplications. -/
theorem minimum_stable_delayed_raw_pure_h_pools
    (ho : HasOrder 12 A b)
    (same : (zeroSpace A 5⊓ghostSpace b : Submodule K (Fin 18→K))=
      zeroSpace A 6⊓ghostSpace b)
    {v : Fin 18→K} (mem : v∈(zeroSpace A 5⊓ghostSpace b : Submodule K (Fin 18→K))) :
    ∀ a,clockCharge (quadraticSeed A b) (reflectedClock A) v a=0 := by
  let M := (zeroSpace A 5⊓ghostSpace b : Submodule K (Fin 18→K))
  let y := reflectedClock A
  let h := quadraticSeed A b
  have stableC {u : Fin 18→K} (inM : u∈M) : diag (nodes A) u∈M := by
    obtain ⟨five,raw⟩ := Submodule.mem_inf.mp inM
    change diag (nodes A) u∈zeroSpace A 5⊓ghostSpace b
    rw [same]
    exact Submodule.mem_inf.mpr ⟨diag_zeroSpace A 5 five,mem_ghostSpace.mpr (fun i=>by
      rw [diag_apply,mul_left_comm,mem_ghostSpace.mp raw i,mul_zero])⟩
  have stableY {u : Fin 18→K} (inM : u∈M) : diag y u∈M := by
    have e : diag y u=u-diag (nodes A) u := by
      ext i
      simp only [diag_apply,y,reflectedClock,Pi.sub_apply,Pi.one_apply,sub_mul,one_mul]
    rw [e]
    exact M.sub_mem inM (stableC inM)
  let marked (k : ℕ) : Fin 18→K := fun i=>y i^k*v i
  have stable (k : ℕ) : marked k∈M := by
    induction k with
    | zero =>
      have z : marked 0=v := by
        ext i
        simp [marked]
      rw [z]
      exact mem
    | succ k hk =>
      have e : marked (k+1)=diag y (marked k) := by
        ext i
        simp only [marked,diag_apply,pow_succ']
        ring
      rw [e]
      exact stableY hk
  have cover : (allPoolSites h y v).card≤18 :=
    (Finset.card_le_card (Finset.filter_subset (fun a=>clockCharge h y v a≠0) (Finset.univ.image y))).trans
      (Finset.card_image_le.trans (by simp))
  apply clock_pools_zero_of_moments h y v 18 cover
  intro k _
  have grade : marked k∈treeSpace A 6 :=
    zeroSpace_le_treeSpace A 6 (zeroSpace_mono A (by decide : 5≤6)
      (Submodule.mem_inf.mp (stable k)).1)
  have pay := mem_annih.mp (reflectedStageRow_annih ho 6 1 (by decide)) _ grade
  have read : clockMoment h y v k=row h (marked k) := rfl
  rw [read]
  exact pay

/-- Only the ordinary living part, not the whole vector, needs to
be at the unit abscissa. The raw part may sit on any actual clocks,
as long as the original physical origin is zero. -/
theorem actual_living_unit_clock_marker_model
    (strict : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b)
    {v : Fin 18→K} (grade : v∈treeSpace A 6) (anchor : v 0=0)
    (only : ∀ i,b i≠0 → nodes A i≠1 → v i=0) :
    v-(42*row b v)•unitSixModel A∈zeroSpace A 6 := by
  let P := unitSixModel A
  have gradeP : P∈treeSpace A 6 := coeffEval_mem_treeSpace _ _ _
  have anchorP : P 0=0 := by
    dsimp only [P,unitSixModel]
    rw [coeffEval_origin strict]
    norm_num [unitSixCoeff]
  have probes (k : ℕ) : probe A b k v=row b v := by
    change row (fun i=>b i*(nodes A i)^k) v=row b v
    simp only [row_apply,dotProduct]
    apply Finset.sum_congr rfl
    intro i _
    by_cases one : nodes A i=1
    · simp only [one,one_pow,mul_one]
    · by_cases live : b i=0
      · simp [live]
      · rw [only i live one,mul_zero,mul_zero]
  apply origin_paid_probes_pure strict ho (q:=6) (by decide) (by decide)
    ((treeSpace A 6).sub_mem grade ((treeSpace A 6).smul_mem _ gradeP))
  · simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,anchor,anchorP,mul_zero,sub_zero]
  · intro k hk
    have test : probe A b k P=(1:K)/42 := paid_unitSixModel_probe ho ⟨k,hk⟩
    rw [map_sub,map_smul,probes k,test,smul_eq_mul]
    field_simp <;> ring

#print axioms minimum_stable_delayed_exists_terminal_dual
#print axioms minimum_stable_delayed_raw_pure_h_pools
#print axioms actual_living_unit_clock_marker_model

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
