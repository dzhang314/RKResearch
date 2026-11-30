module
public import ERK12BetaOneUnmarkedSpread
public import RKCert.ReviewedNative.ERK11NativeClockCharts
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace RKResearch.Certified.Graded.WeightedNative

open RKResearch Reverse FiniteRootedTree Module ERK11PaidPrefix ERK11BudgetFive
open RKCert.OneEscape RKCert.Endpoint.WeightedClock
open scoped Matrix FiniteRootedTree

noncomputable section
variable {K : Type*} [Field K]

private theorem beta_power_clockMoment {s : ℕ} (c h v : Fin s→K) (j : ℕ) :
    row ((diag c^j) h) v=clockMoment h c v j := by
  have d : (diag c)^j=diag (fun i=>(c i)^j) := by
    rw [diag,LinearMap.pow_mulLeft]
    rfl
  rw [d,row_diag]
  apply congrArg (row h)
  funext i
  simp only [diag_apply]

/-- Exact finite evaluation of a genuine weighted clock-band
annihilator; physical repeated labels are retained. -/
theorem beta_mem_of_clock_band_annih {s n : ℕ} {V : Submodule K (Fin s→K)}
    {c h : Fin s→K} (eq : annih V=weightedBand c h n) (v : Fin s→K) :
    v∈V ↔ ∀ j<n,clockMoment h c v j=0 := by
  rw [ERK12.WidthEighteen.weightedBand_eq_actual_clock_chain] at eq
  constructor
  · intro hv j hj
    have a : (diag c^j) h∈annih V := by
      rw [eq]
      exact ((clock_chain_le_iff (T:=diag c) (U:=⊥) (w:=h) n).mp le_rfl).2 j hj
    rw [←beta_power_clockMoment]
    exact mem_annih.mp a v hv
  · intro marks
    have az : annih V ≤ (row v).ker := by
      rw [eq]
      apply (clock_chain_le_iff n).mpr
      refine ⟨bot_le,fun j hj=>?_⟩
      change row v ((diag c^j) h)=0
      rw [row_apply,dotProduct_comm,←row_apply,beta_power_clockMoment]
      exact marks j hj
    rw [←annih_annih V]
    exact mem_annih.mpr fun w hw=>az hw

variable [CharZero K]
variable {A : Matrix (Fin 16) (Fin 16) K} {b : Fin 16→K} {r : ℕ}

/-- The old structural clock chart has an optional mark keyed to its
ordinary-style defect. It is absent for a true shift-one output:
the same unary tap weighs one half its reflected clock read. This
does not apply any ordinary-order theorem to that output. -/
theorem beta_one_ordinary_style_seed_ne (ho : HasBetaOrder 1 r A b) (paid : 2≤r) :
    firstSeed A b≠0 := by
  intro zero
  have leaf : normTree A .leaf=(1:Fin 16→K) := by simp [normTree,forestFactorial,Φ]
  have t : tap A b 1 (1:Fin 16→K)=betaValue K 2 1 := by
    have e := beta_tap_normTree ho 1 .leaf (by simpa only [order,PNat.one_coe] using paid)
    rw [leaf] at e
    exact e
  have live : tap A b 1 (1:Fin 16→K)≠0 := by
    rw [t]
    norm_num [betaValue,Nat.factorial_succ]
  have one : (1:Fin 16→K)∈treeSpace A 0 := one_mem_treeSpace A 0
  have a := beta_reflectedProbe_tap ho 0 1 (mat A (1:Fin 16→K)) (mat_treeSpace A 0 one) (by omega)
  have aread : reflectedProbe A b 0 0 (mat A (1:Fin 16→K))=tap A b 1 (1:Fin 16→K) := by
    calc
      _ = tap A b 0 (mat A (1:Fin 16→K)) := by simpa only [betaRise,one_mul] using a
      _ = _ := (tap_succ 0 _).symm
  have y := beta_reflectedProbe_tap ho 1 0 (1:Fin 16→K) one paid
  rw [show betaRise K 1 1=(2:K) by norm_num [betaRise]] at y
  have e : row (reflectedStageRow A b 0) (1:Fin 16→K)=0 := by
    change row (firstSeed A b) (1:Fin 16→K)=0
    rw [zero]
    simp
  rw [reflectedStageRow_pair,Nat.zero_add,Nat.cast_one,one_mul,aread,y] at e
  apply live
  linear_combination -e

/-- The actual wide weighted seed feeds the existing *structural*
unmarked clock-chart type on the original weighted coefficient row.
No ordinary-order hypothesis is needed or supplied to this chart. -/
theorem beta_one_wide_actual_unmarked_chart (ha : ∀ i j,i≤j→A i j=0)
    (ho : HasBetaOrder 1 r A b) (paid : 11≤r) (wide : 6≤(betaOneSites A b).card) :
    NativeClockChart A b 5 (betaOneH A b) 0 := by
  have S := beta_one_wide_clock_spread ha ho paid wide
  have old := beta_one_ordinary_style_seed_ne ho (by omega)
  have bank (j : ℕ) : gradeBand A b j=treeSpace A (5+j) := by
    simp [gradeBand,markedTreeSpace,terminalMark,old]
  have top : treeSpace A 10=⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fin_fun K]
    exact S.rank 5 (by decide)
  have row0 (v : Fin 16→K) : row (0:Fin 16→K) v=0 := by simp
  refine ⟨?_,?_,?_⟩
  · intro v
    rw [row0,row0,mul_zero]
  · intro v
    simp only [bank 5,show 5+5=10 from rfl,top,row0,Submodule.mem_top]
  · intro j hj v
    rw [bank j,row0]
    have e := beta_mem_of_clock_band_annih (S.bank j (by omega)) v
    exact ⟨fun hv=>⟨rfl,e.mp hv⟩,fun hh=>e.mpr hh.2⟩

#print axioms beta_mem_of_clock_band_annih
#print axioms beta_one_ordinary_style_seed_ne
#print axioms beta_one_wide_actual_unmarked_chart

end
end RKResearch.Certified.Graded.WeightedNative
end
