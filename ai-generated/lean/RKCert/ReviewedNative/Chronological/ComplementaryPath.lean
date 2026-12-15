module

public import RKCert.ReviewedNative.ACWordComplementarySum
import RKCert.ReviewedNative.Chronological.WordRankStep
import Mathlib.Data.Nat.Sqrt
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # Replay a fixed mixed complementary schedule, without a grid search -/

namespace RKResearch.Certified.Graded.Chronological

/-- Advance the front, retreat the rear, or pay both sides together. -/
inductive DirkChargeMove where
  | front
  | rear
  | pair

def DirkChargeMove.frontWidth : DirkChargeMove → ℕ
  | .front => 1
  | .rear => 0
  | .pair => 2

def DirkChargeMove.rearWidth : DirkChargeMove → ℕ
  | .front => 0
  | .rear => 1
  | .pair => 2

def dirkPathLayer (j : ℕ) : ℕ := (Nat.sqrt (8*j+1)-1)/4

def DirkChargeMove.credit (z i j : ℕ) : DirkChargeMove → ℕ
  | .front => dirkPathLayer (i+1)
  | .rear => dirkPathLayer j
  | .pair => i+j-z

def dirkPathLayerPaid (j : ℕ) : Bool :=
  let k := dirkPathLayer j
  decide (0 < k ∧ 2*k*k+k ≤ j)

def DirkChargeMove.paid (p z i j : ℕ) : DirkChargeMove → Bool
  | .front => dirkPathLayerPaid (i+1)
  | .rear => dirkPathLayerPaid j
  | .pair => decide (i+(j-2)+max i (j-2)+2 ≤ p ∧ z ≤ i+j)

/-- Replay a proposed path from grade pair (i,j). Reject overspending,
any unpaid move, or an incorrect final grade pair. -/
def complementaryPathCredit (p z : ℕ) : List DirkChargeMove → ℕ → ℕ → Option ℕ
  | [], i, j => if i = p/2 ∧ j = 1+p%2 then some 0 else none
  | m::ms, i, j =>
    if i+m.frontWidth ≤ p/2 ∧ 1+p%2+m.rearWidth ≤ j ∧ m.paid p z i j = true then
      (complementaryPathCredit p z ms (i+m.frontWidth) (j-m.rearWidth)).map
        (fun g => g + m.credit z i j)
    else none

end RKResearch.Certified.Graded.Chronological

namespace RKResearch.Certified.Graded

open Chronological Module

variable {K : Type*} [Field K] {p s z : ℕ}
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}

private noncomputable abbrev F (A : Matrix (Fin s) (Fin s) K) (j : ℕ) := finrank K (acWordZeroSpace A j)
private noncomputable abbrev R (A : Matrix (Fin s) (Fin s) K) (b : Fin s → K) (j : ℕ) :=
  finrank K (reverseWordDefect A b j)

private theorem layer_gain (ho : HasACWordOrder p A b) (ha : A.IsLowerTriangular)
    {j : ℕ} (hj : j ≤ p/2) (pay : dirkPathLayerPaid j = true) :
    F A (j-1) + dirkPathLayer j ≤ F A j ∧ R A b (j-1) + dirkPathLayer j ≤ R A b j := by
  let k := dirkPathLayer j
  have ⟨pos, small⟩ : 0 < k ∧ 2*k*k+k ≤ j := of_decide_eq_true pay
  have big := Nat.mul_le_mul (Nat.mul_le_mul_left 2 pos) pos
  let d := 2*k*k+k-1
  have step := ho.two_sided_rank_step (e:=0) (n:=j-2) (k:=k) (d:=d)
    (by decide) (fun _ _ h => ha (by simpa using h))
    (by unfold d; omega) (by simp only [Nat.sub_zero, Nat.add_zero]; unfold d; omega)
    (by unfold d; omega) (by unfold d; omega) (Or.inl (by unfold d; omega))
  change F A (j-2+1)+k ≤ F A (j-2+2) ∧ R A b (j-2+1)+k ≤ R A b (j-2+2) at step
  rwa [show j-2+1 = j-1 by omega, show j-2+2 = j by omega] at step

private theorem move_gain (ho : HasACWordOrder p A b) (ha : A.IsLowerTriangular)
    (hz : (zeroDiagonalSites A Finset.univ).card ≤ z) {i j : ℕ}
    (high : j ≤ (p-1)/2) (m : DirkChargeMove)
    (fu : i+m.frontWidth ≤ p/2) (rl : 1+p%2+m.rearWidth ≤ j) (paid : m.paid p z i j = true) :
    F A i + R A b (j-m.rearWidth) + m.credit z i j ≤ F A (i+m.frontWidth) + R A b j := by
  cases m with
  | front =>
    have gain := (layer_gain ho ha (j:=i+1) fu paid).1
    simp only [DirkChargeMove.rearWidth, DirkChargeMove.frontWidth, DirkChargeMove.credit,
      Nat.sub_zero]
    rw [show i+1-1 = i by omega] at gain
    omega
  | rear =>
    have gain := (layer_gain ho ha (j:=j) (by omega) paid).2
    simp only [DirkChargeMove.rearWidth, DirkChargeMove.frontWidth, DirkChargeMove.credit,
      Nat.add_zero]
    omega
  | pair =>
    have ⟨pay, credit⟩ : i+(j-2)+max i (j-2)+2 ≤ p ∧ z ≤ i+j := of_decide_eq_true paid
    have step := ho.complementary_two_grade_step ha pay
    simp only [DirkChargeMove.rearWidth, DirkChargeMove.frontWidth, DirkChargeMove.credit] at rl ⊢
    change F A i + R A b (j-2) + i+(j-2)+2 ≤ F A (i+2) + R A b (j-2+2) +
      (zeroDiagonalSites A Finset.univ).card at step
    rw [show j-2+2 = j by omega] at step
    omega

private theorem replay_gain (ho : HasACWordOrder p A b) (ha : A.IsLowerTriangular)
    (hz : (zeroDiagonalSites A Finset.univ).card ≤ z) (moves : List DirkChargeMove) :
    ∀ {i j g}, j ≤ (p-1)/2 → complementaryPathCredit p z moves i j = some g →
      F A i + R A b (1+p%2) + g ≤ F A (p/2) + R A b j := by
  induction moves with
  | nil =>
    intro i j g high verify
    unfold complementaryPathCredit at verify
    split at verify
    · rename_i h
      obtain ⟨rfl, rfl⟩ := h
      simp only [Option.some.injEq] at verify
      rw [← verify, Nat.add_zero]
    · contradiction
  | cons m ms ih =>
    intro i j g high verify
    unfold complementaryPathCredit at verify
    split at verify
    · rename_i h
      cases hr : complementaryPathCredit p z ms (i+m.frontWidth) (j-m.rearWidth) with
      | none => simp [hr] at verify
      | some c =>
        simp only [hr, Option.map_some, Option.some.injEq] at verify
        have next := ih (by omega) hr
        have step := move_gain ho ha hz high m h.1 h.2.1 h.2.2
        omega
    · contradiction

/-- Any fixed path accepted by the arithmetic checker gives a stage bound.
No optimality claim for the path or algorithm for finding one is needed. -/
theorem HasACWordOrder.dirk_stages_of_complementary_path
    (ho : HasACWordOrder p A b) (ha : A.IsLowerTriangular) (hp : 4 ≤ p)
    (hz : (zeroDiagonalSites A Finset.univ).card ≤ z) {moves : List DirkChargeMove} {g : ℕ}
    (verify : complementaryPathCredit p z moves 2 ((p-1)/2) = some g) :
    (p-1)/2+2+g ≤ s := by
  have pay := replay_gain ho ha hz moves le_rfl verify
  have budget := ho.dirk_stage_lower_of_disjoint_charges ha hp ({()} : Finset Unit)
    (fun _ => 2) (fun _ => p/2) (fun _ => 1+p%2) (fun _ => (p-1)/2) (fun _ => g)
    (fun _ _ => ⟨le_rfl, by omega, le_rfl⟩) (fun _ _ => ⟨le_rfl, by omega, le_rfl⟩)
    (by simp [Set.Pairwise]) (by simp [Set.Pairwise])
    (fun _ _ => by change g ≤ F A (p/2) - F A 2 + (R A b ((p-1)/2) - R A b (1+p%2)); omega)
  simpa using budget

end RKResearch.Certified.Graded
