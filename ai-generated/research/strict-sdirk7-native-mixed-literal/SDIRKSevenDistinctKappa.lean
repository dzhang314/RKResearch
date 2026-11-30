module
public import SDIRKSevenAnchoredLiteralMoments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! # The two kappa guards follow from actual distinctness and paid support -/
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch Reverse
open scoped Matrix BigOperators

noncomputable section

variable {K : Type*} [Field K]
variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8 → K} {γ : K}

private theorem zero_of_single_site_sum (w : Fin 8 → K) (q : Fin 8)
    (away : ∀ i, i≠q → w i=0) (mass : (∑ i : Fin 8,w i)=0) : w=0 := by
  rw [Finset.sum_eq_single q (fun i _ hi => away i hi) (by simp)] at mass
  funext i
  change w i=0
  by_cases e : i=q
  · rwa [e]
  · exact away i e

/-- Distinct actual physical reflected clocks are equivalent to distinct
actual original labels for the purposes of the guards, even before
introducing a particular nonzero horizon. -/
theorem distinct_nodes_of_literalClock (rear : Bool) (z : K)
    (h : Function.Injective (literalModelClock rear z A)) : Function.Injective (nodes A) := by
  intro i j eq
  apply h
  cases rear <;> simp [literalModelClock,reflectedClock,eq]

/-- The literal first-pair seed cannot vanish when the weighted seed is
visible and the actual labels are distinct. No tap or closure is used. -/
theorem actual_front_kappa_nonzero_of_distinct
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ)
    (hγ : γ≠0) (vis : weightedSeed A b≠0) (distinct : Function.Injective (nodes A)) :
    arithmeticKappa (frontFirstGap γ A)≠0 := by
  intro κ
  let g := SDIRKSix.seed A
  let w := weightedSeed A b
  have sg : g 1=γ^2*arithmeticKappa (frontFirstGap γ A) := by
    change SDIRKSix.seed A 1=_
    rw [SDIRKSeven.seed₁ ha hd,(actual_front_local_reads ho ha hd hγ).firstTap]
    unfold arithmeticKappa
    ring
  have z1 : g 1=0 := by rw [sg,κ,mul_zero]
  have e : γ^2 • (diag (nodes A) g-γ • g)=
      g 1 • SDIRKSix.tapMap A γ g := SDIRKSeven.cubic_seed_clock ho ha hd hγ
  rw [z1,zero_smul] at e
  have off (i : Fin 8) (hi : i≠0) : w i=0 := by
    have f : γ^2*(nodes A i*g i-γ*g i)=0 := congrFun e i
    have nf : nodes A i-γ≠0 := by
      rw [← SDIRKSeven.clock₀ ha hd]
      exact sub_ne_zero.mpr (fun ht => hi (distinct ht))
    have mulz : (nodes A i-γ)*g i=0 := by
      have h := (mul_eq_zero.mp f).resolve_left (pow_ne_zero 2 hγ)
      linear_combination h
    change b i*g i=0
    rw [(mul_eq_zero.mp mulz).resolve_left nf,mul_zero]
  have one : (1:Fin 8→K)∈treeSpace A 4 := by
    simpa using (Φ_mem_treeSpace (j:=4) A .leaf (by decide))
  have mass : (∑ i : Fin 8,w i)=0 := by
    simpa [w,row_apply,dotProduct] using (mem_annih.mp (weightedSeed_paid_four ho) _ one)
  exact vis (zero_of_single_site_sum w 0 off mass)

/-- The literal rear first-pair seed guard follows from the raw D₂ row.
It does not require a visible original quadratic seed. -/
theorem actual_rear_kappa_nonzero_of_distinct
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ)
    (hγ : γ≠0) (distinct : Function.Injective (nodes A)) :
    arithmeticKappa (rearFirstGap γ A)≠0 := by
  intro κ
  let r := reflectedD₂ A b
  let δ := nodes A 7-nodes A 6
  have gap : δ=γ*rearFirstGap γ A := by
    unfold δ rearFirstGap
    field_simp [hγ]
  have kk : γ^2+2*γ*δ-δ^2=γ^2*arithmeticKappa (rearFirstGap γ A) := by
    rw [gap]
    unfold arithmeticKappa
    ring
  have e : γ^2 • (diag (reflectedClock A) r-γ • r)=
      (γ^2+2*γ*δ-δ^2) • (mat A.transpose r-γ • r) :=
    actual_D₂_clock ho ha hd hγ
  rw [kk,κ,mul_zero,zero_smul] at e
  have y7 : reflectedClock A 7=γ := (reflected_terminal_clocks ho ha hd hγ).1
  have off (i : Fin 8) (hi : i≠7) : r i=0 := by
    have f : γ^2*(reflectedClock A i*r i-γ*r i)=0 := congrFun e i
    have nf : reflectedClock A i-γ≠0 := by
      rw [←y7]
      intro ht
      apply hi
      apply distinct
      change (1-nodes A i)-(1-nodes A 7)=0 at ht
      linear_combination -ht
    have mulz : (reflectedClock A i-γ)*r i=0 := by
      have h := (mul_eq_zero.mp f).resolve_left (pow_ne_zero 2 hγ)
      linear_combination h
    exact (mul_eq_zero.mp mulz).resolve_left nf
  have one : (1:Fin 8→K)∈treeSpace A 4 := by
    simpa using (Φ_mem_treeSpace (j:=4) A .leaf (by decide))
  have mass : (∑ i : Fin 8,r i)=0 := by
    simpa [row_apply,dotProduct] using (mem_annih.mp (reflectedD₂_mem ho) _ one)
  have re : r 7=b 7*γ^2 := (reflectedD₂_terminal_reads ho ha hd hγ).1
  have r7 : r 7≠0 := by
    rw [re]
    exact mul_ne_zero (terminal_chronology ho ha hd hγ).1 (pow_ne_zero 2 hγ)
  exact r7 (congrFun (zero_of_single_site_sum r 7 off mass) 7)

#print axioms actual_front_kappa_nonzero_of_distinct
#print axioms actual_rear_kappa_nonzero_of_distinct

end
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
