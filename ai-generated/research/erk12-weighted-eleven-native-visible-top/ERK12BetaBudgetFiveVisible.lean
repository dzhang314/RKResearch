module
public import ERK12BetaPaidR3Cut
public import RKCert.ReviewedNative.ERK11BudgetFiveNativeVisible
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.WeightedNative
open RKResearch ERK11PaidPrefix ERK11BudgetFive
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b v : Fin s→K}
variable {m n g p : ℕ}

lemma beta_native_budget_four_read
    (ha : ∀ i j,i≤j→A i j=0) (ho : HasBetaOrder m p A b)
    (hn : n+5=s) (fee : g+5≤p) (hv : v∈treeSpace A g)
    (h : LateAt n v) (live : tap A b 4 v≠0) :
    (physicalY A n≠physicalY A (n+1) → (tap A b 3 v)^2=tap A b 2 v*tap A b 4 v) ∧
    (physicalY A n=physicalY A (n+1) → ((m+4:ℕ):K)*tap A b 4 v=physicalY A n*tap A b 3 v) := by
  let a := topRatio A b v 4
  let r₂ := reciprocalTwo A b v 4
  have a_def : tap A b 3 v=a*tap A b 4 v := (div_mul_cancel₀ _ live).symm
  have r_def : tap A b 2 v=(a^2-r₂)*tap A b 4 v := by
    have e : r₂*tap A b 4 v=a*tap A b 3 v-tap A b 2 v := div_mul_cancel₀ _ live
    rw [a_def] at e
    linear_combination e
  have cut := beta_native_paid_R3_cut ha ho (L:=4) hn fee hv h live 1 0 (by decide) (by decide)
  exact budgetFour_visible_read live a_def r_def cut
    (fun eq => by simpa using beta_equal_actual_adjacent_paid ha ho (L:=4) hn fee hv h (j:=0) (by decide) eq)

/-- Actual top/penultimate wedge on the complete budget-four late space,
including vectors with zero top tap. -/
theorem beta_native_budget_four_wedge
    (ha : ∀ i j,i≤j→A i j=0) (ho : HasBetaOrder m p A b)
    (hn : n+5=s) (fee : g+5≤p) {u w : Fin s→K}
    (hu : u∈treeSpace A g) (lu : LateAt n u) (live : tap A b 4 u≠0)
    (hw : w∈treeSpace A g) (lw : LateAt n w) :
    tap A b 3 w*tap A b 4 u=tap A b 3 u*tap A b 4 w := by
  let V := lateRooted A g n
  let T := (tap A b 4).comp V.subtype
  let P := (tap A b 3).comp V.subtype
  let Q := (tap A b 2).comp V.subtype
  let uu : V := ⟨u,hu,lu⟩
  let ww : V := ⟨w,hw,lw⟩
  have r (v : V) (nz : T v≠0) := beta_native_budget_four_read ha ho hn fee v.property.1 v.property.2 nz
  have J := lateFour_wedge T P Q uu live (physicalY A n) (physicalY A (n+1)) ((m+4:ℕ):K)
    (Nat.cast_ne_zero.mpr (by omega)) (fun eq v nz => (r v nz).2 eq) (fun ne v nz => (r v nz).1 ne) ww
  exact J

lemma beta_native_budget_five_geometric
    (ha : ∀ i j,i≤j→A i j=0) (ho : HasBetaOrder m p A b)
    (hn : n+6=s) (fee : g+6≤p) (hv : v∈treeSpace A g)
    (h : LateAt n v) (live : tap A b 5 v≠0) :
    tap A b 4 v=topRatio A b v 5*tap A b 5 v ∧
    tap A b 3 v=(topRatio A b v 5)^2*tap A b 5 v := by
  let a := topRatio A b v 5
  let r₂ := reciprocalTwo A b v 5
  have a_def : tap A b 4 v=a*tap A b 5 v := (div_mul_cancel₀ _ live).symm
  have eq_adj (j : ℕ) (lt : j<5) (eq : physicalY A (n+j)=physicalY A (n+j+1)) :
      ((m+(5-j):ℕ):K)=physicalY A (n+j)*a := by
    apply mul_right_cancel₀ live
    rw [mul_assoc,←a_def]
    exact beta_equal_actual_adjacent_paid ha ho (L:=5) hn fee hv h lt eq
  have c₀ := beta_native_paid_R3_cut ha ho (L:=5) hn fee hv h live 1 1 (by decide) (by decide)
  have c₁ := beta_native_paid_R3_cut ha ho (L:=5) hn fee hv h live 2 0 (by decide) (by decide)
  have z : r₂=0 := budgetFive_reciprocal_two_zero (m:=(m:K)) c₀ c₁
    (fun eq => by simpa only [Nat.sub_zero,Nat.cast_add,Nat.cast_ofNat] using eq_adj 0 (by decide) eq)
    (fun eq => by simpa only [Nat.reduceSub,Nat.cast_add,Nat.cast_ofNat] using eq_adj 1 (by decide) eq)
  refine ⟨a_def,?_⟩
  have e : r₂*tap A b 5 v=a*tap A b 4 v-tap A b 3 v := div_mul_cancel₀ _ live
  rw [z,zero_mul,a_def] at e
  change tap A b 3 v = a^2*tap A b 5 v
  linear_combination e

/-- Budget-five penultimate vanishing in the genuinely visible branch.
All scalar cuts, endpoint guards, actual next vectors, and paid grades
are derived internally from rooted-tree order and literal chronology. -/
theorem beta_native_budget_five_visible_penultimate
    (ha : ∀ i j,i≤j→A i j=0) (ho : HasBetaOrder m p A b)
    (hn : n+6=s) (fee : g+6≤p) (hv : v∈treeSpace A g)
    (h : LateAt n v) (live : tap A b 5 v≠0) : tap A b 4 v=0 := by
  let a := topRatio A b v 5
  let y := physicalY A n
  let u := mat A v
  let w := Ymap A v-y•v
  obtain ⟨a_def,q_def⟩ := beta_native_budget_five_geometric ha ho hn fee hv h live
  have mu : u∈treeSpace A (g+1) := mat_treeSpace A g hv
  have mw : w∈treeSpace A (g+1) := (treeSpace A (g+1)).sub_mem (Ymap_mem_tree hv)
    ((treeSpace A (g+1)).smul_mem y (treeSpace_mono A (by omega) hv))
  have lu : LateAt (n+1) u := h.mat ha
  have lw : LateAt (n+1) w := h.Y_head (by omega)
  have tU : tap A b 4 u=tap A b 5 v := (tap_succ 4 v).symm
  have pU : tap A b 3 u=a*tap A b 5 v := (tap_succ 3 v).symm.trans a_def
  have tW : tap A b 4 w=((m:K)+5)*tap A b 5 v-y*(a*tap A b 5 v) := by
    simp only [w,map_sub,map_smul,smul_eq_mul]
    rw [beta_tap_one_reflected_clock ho v hv (by omega),a_def]
    simp only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    ring
  have pW : tap A b 3 w=((m:K)+4)*(a*tap A b 5 v)-y*(a^2*tap A b 5 v) := by
    simp only [w,map_sub,map_smul,smul_eq_mul]
    rw [beta_tap_one_reflected_clock ho v hv (by omega),a_def,q_def]
    simp only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    ring
  have ratio := beta_native_budget_four_wedge ha ho (n:=n+1) (g:=g+1) (by omega) (by omega)
    mu lu (tU.symm ▸ live) mw lw
  rw [a_def]
  exact budgetFive_visible_penultimate_zero (tap A b 4) (tap A b 3) u w (tap A b 5 v)
    a y (m:K) live tU pU tW pW ratio

#print axioms beta_native_budget_four_read
#print axioms beta_native_budget_four_wedge
#print axioms beta_native_budget_five_visible_penultimate

end
end RKResearch.Certified.Graded.WeightedNative
end
