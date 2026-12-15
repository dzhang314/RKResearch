module

import RKCert.ReviewedNative.Chronological.WordRankBudget

open RKResearch RKResearch.Certified.Graded

#check @HasACWordOrder.physical_rank_budget
#print axioms HasACWordOrder.physical_rank_budget
#check @wordRankThreshold
#print axioms wordRankThreshold
#check @wordRankCharge
#print axioms wordRankCharge
#check @HasACWordOrder.two_sided_stages_field
#print axioms HasACWordOrder.two_sided_stages_field
#check @HasACWordOrder.two_sided_stages
#print axioms HasACWordOrder.two_sided_stages

variable {R : Type*} [CommRing R] [Nontrivial R] {s : ℕ}
    {A : Matrix (Fin s) (Fin s) R} {b : Fin s → R}

example (h : HasACWordOrder 256 A b) (ha : A.IsLowerTriangular) : 1312 ≤ s := by
  have floor := h.two_sided_stages (e:=0) (by decide) (fun _ _ lt => ha lt) (by decide) 7
  exact le_trans (by decide) floor

example (h : HasACWordOrder 256 A b) (ha : ∀ i j, i ≤ j → A i j = 0) : 1427 ≤ s := by
  have floor := h.two_sided_stages (e:=1) (by decide) (fun i j lt => ha i j (Nat.le_of_lt_succ lt)) (by decide) 8
  exact le_trans (by decide) floor

example (h : HasACWordOrder 70 A b) (ha : A.IsLowerTriangular) : 181 ≤ s := by
  have floor := h.two_sided_stages (e:=0) (by decide) (fun _ _ lt => ha lt) (by decide) 3
  exact le_trans (by decide) floor

example (h : HasACWordOrder 70 A b) (ha : ∀ i j, i ≤ j → A i j = 0) : 214 ≤ s := by
  have floor := h.two_sided_stages (e:=1) (by decide) (fun i j lt => ha i j (Nat.le_of_lt_succ lt)) (by decide) 4
  exact le_trans (by decide) floor

example (h : HasACWordOrder 30 A b) (ha : A.IsLowerTriangular) : 52 ≤ s := by
  have floor := h.two_sided_stages (e:=0) (by decide) (fun _ _ lt => ha lt) (by decide) 2
  exact le_trans (by decide) floor

example (h : HasACWordOrder 30 A b) (ha : ∀ i j, i ≤ j → A i j = 0) : 62 ≤ s := by
  have floor := h.two_sided_stages (e:=1) (by decide) (fun i j lt => ha i j (Nat.le_of_lt_succ lt)) (by decide) 2
  exact le_trans (by decide) floor

example (h : HasACWordOrder 28 A b) (ha : A.IsLowerTriangular) : 47 ≤ s := by
  have floor := h.two_sided_stages (e:=0) (by decide) (fun _ _ lt => ha lt) (by decide) 2
  exact le_trans (by decide) floor

example (h : HasACWordOrder 28 A b) (ha : ∀ i j, i ≤ j → A i j = 0) : 57 ≤ s := by
  have floor := h.two_sided_stages (e:=1) (by decide) (fun i j lt => ha i j (Nat.le_of_lt_succ lt)) (by decide) 2
  exact le_trans (by decide) floor

example (h : HasACWordOrder 20 A b) (ha : A.IsLowerTriangular) : 27 ≤ s := by
  have floor := h.two_sided_stages (e:=0) (by decide) (fun _ _ lt => ha lt) (by decide) 2
  exact le_trans (by decide) floor

example (h : HasACWordOrder 20 A b) (ha : ∀ i j, i ≤ j → A i j = 0) : 37 ≤ s := by
  have floor := h.two_sided_stages (e:=1) (by decide) (fun i j lt => ha i j (Nat.le_of_lt_succ lt)) (by decide) 2
  exact le_trans (by decide) floor

example (h : HasACWordOrder 19 A b) (ha : A.IsLowerTriangular) : 25 ≤ s := by
  have floor := h.two_sided_stages (e:=0) (by decide) (fun _ _ lt => ha lt) (by decide) 1
  exact le_trans (by decide) floor

example (h : HasACWordOrder 19 A b) (ha : ∀ i j, i ≤ j → A i j = 0) : 35 ≤ s := by
  have floor := h.two_sided_stages (e:=1) (by decide) (fun i j lt => ha i j (Nat.le_of_lt_succ lt)) (by decide) 2
  exact le_trans (by decide) floor

example (h : HasACWordOrder 18 A b) (ha : A.IsLowerTriangular) : 23 ≤ s := by
  have floor := h.two_sided_stages (e:=0) (by decide) (fun _ _ lt => ha lt) (by decide) 1
  exact le_trans (by decide) floor

example (h : HasACWordOrder 18 A b) (ha : ∀ i j, i ≤ j → A i j = 0) : 32 ≤ s := by
  have floor := h.two_sided_stages (e:=1) (by decide) (fun i j lt => ha i j (Nat.le_of_lt_succ lt)) (by decide) 2
  exact le_trans (by decide) floor

example (h : HasACWordOrder 17 A b) (ha : A.IsLowerTriangular) : 22 ≤ s := by
  have floor := h.two_sided_stages (e:=0) (by decide) (fun _ _ lt => ha lt) (by decide) 1
  exact le_trans (by decide) floor

example (h : HasACWordOrder 17 A b) (ha : ∀ i j, i ≤ j → A i j = 0) : 30 ≤ s := by
  have floor := h.two_sided_stages (e:=1) (by decide) (fun i j lt => ha i j (Nat.le_of_lt_succ lt)) (by decide) 2
  exact le_trans (by decide) floor

example (h : HasACWordOrder 16 A b) (ha : A.IsLowerTriangular) : 20 ≤ s := by
  have floor := h.two_sided_stages (e:=0) (by decide) (fun _ _ lt => ha lt) (by decide) 1
  exact le_trans (by decide) floor

example (h : HasACWordOrder 16 A b) (ha : ∀ i j, i ≤ j → A i j = 0) : 27 ≤ s := by
  have floor := h.two_sided_stages (e:=1) (by decide) (fun i j lt => ha i j (Nat.le_of_lt_succ lt)) (by decide) 2
  exact le_trans (by decide) floor

example (h : HasACWordOrder 15 A b) (ha : A.IsLowerTriangular) : 19 ≤ s := by
  have floor := h.two_sided_stages (e:=0) (by decide) (fun _ _ lt => ha lt) (by decide) 1
  exact le_trans (by decide) floor

example (h : HasACWordOrder 15 A b) (ha : ∀ i j, i ≤ j → A i j = 0) : 25 ≤ s := by
  have floor := h.two_sided_stages (e:=1) (by decide) (fun i j lt => ha i j (Nat.le_of_lt_succ lt)) (by decide) 2
  exact le_trans (by decide) floor

example (h : HasACWordOrder 14 A b) (ha : A.IsLowerTriangular) : 17 ≤ s := by
  have floor := h.two_sided_stages (e:=0) (by decide) (fun _ _ lt => ha lt) (by decide) 1
  exact le_trans (by decide) floor

example (h : HasACWordOrder 14 A b) (ha : ∀ i j, i ≤ j → A i j = 0) : 22 ≤ s := by
  have floor := h.two_sided_stages (e:=1) (by decide) (fun i j lt => ha i j (Nat.le_of_lt_succ lt)) (by decide) 2
  exact le_trans (by decide) floor

example (h : HasACWordOrder 13 A b) (ha : A.IsLowerTriangular) : 16 ≤ s := by
  have floor := h.two_sided_stages (e:=0) (by decide) (fun _ _ lt => ha lt) (by decide) 1
  exact le_trans (by decide) floor

example (h : HasACWordOrder 13 A b) (ha : ∀ i j, i ≤ j → A i j = 0) : 20 ≤ s := by
  have floor := h.two_sided_stages (e:=1) (by decide) (fun i j lt => ha i j (Nat.le_of_lt_succ lt)) (by decide) 2
  exact le_trans (by decide) floor

example (h : HasACWordOrder 12 A b) (ha : A.IsLowerTriangular) : 14 ≤ s := by
  have floor := h.two_sided_stages (e:=0) (by decide) (fun _ _ lt => ha lt) (by decide) 1
  exact le_trans (by decide) floor

example (h : HasACWordOrder 12 A b) (ha : ∀ i j, i ≤ j → A i j = 0) : 17 ≤ s := by
  have floor := h.two_sided_stages (e:=1) (by decide) (fun i j lt => ha i j (Nat.le_of_lt_succ lt)) (by decide) 2
  exact le_trans (by decide) floor

example (h : HasACWordOrder 11 A b) (ha : A.IsLowerTriangular) : 13 ≤ s := by
  have floor := h.two_sided_stages (e:=0) (by decide) (fun _ _ lt => ha lt) (by decide) 1
  exact le_trans (by decide) floor

example (h : HasACWordOrder 11 A b) (ha : ∀ i j, i ≤ j → A i j = 0) : 15 ≤ s := by
  have floor := h.two_sided_stages (e:=1) (by decide) (fun i j lt => ha i j (Nat.le_of_lt_succ lt)) (by decide) 1
  exact le_trans (by decide) floor

example (h : HasACWordOrder 10 A b) (ha : A.IsLowerTriangular) : 11 ≤ s := by
  have floor := h.two_sided_stages (e:=0) (by decide) (fun _ _ lt => ha lt) (by decide) 1
  exact le_trans (by decide) floor

example (h : HasACWordOrder 10 A b) (ha : ∀ i j, i ≤ j → A i j = 0) : 13 ≤ s := by
  have floor := h.two_sided_stages (e:=1) (by decide) (fun i j lt => ha i j (Nat.le_of_lt_succ lt)) (by decide) 1
  exact le_trans (by decide) floor

example (h : HasACWordOrder 9 A b) (ha : A.IsLowerTriangular) : 10 ≤ s := by
  have floor := h.two_sided_stages (e:=0) (by decide) (fun _ _ lt => ha lt) (by decide) 1
  exact le_trans (by decide) floor

example (h : HasACWordOrder 9 A b) (ha : ∀ i j, i ≤ j → A i j = 0) : 12 ≤ s := by
  have floor := h.two_sided_stages (e:=1) (by decide) (fun i j lt => ha i j (Nat.le_of_lt_succ lt)) (by decide) 1
  exact le_trans (by decide) floor

example (h : HasACWordOrder 8 A b) (ha : A.IsLowerTriangular) : 8 ≤ s := by
  have floor := h.two_sided_stages (e:=0) (by decide) (fun _ _ lt => ha lt) (by decide) 1
  exact le_trans (by decide) floor

example (h : HasACWordOrder 8 A b) (ha : ∀ i j, i ≤ j → A i j = 0) : 10 ≤ s := by
  have floor := h.two_sided_stages (e:=1) (by decide) (fun i j lt => ha i j (Nat.le_of_lt_succ lt)) (by decide) 1
  exact le_trans (by decide) floor

example (h : HasACWordOrder 7 A b) (ha : A.IsLowerTriangular) : 7 ≤ s := by
  have floor := h.two_sided_stages (e:=0) (by decide) (fun _ _ lt => ha lt) (by decide) 1
  exact le_trans (by decide) floor

example (h : HasACWordOrder 7 A b) (ha : ∀ i j, i ≤ j → A i j = 0) : 9 ≤ s := by
  have floor := h.two_sided_stages (e:=1) (by decide) (fun i j lt => ha i j (Nat.le_of_lt_succ lt)) (by decide) 1
  exact le_trans (by decide) floor

example (h : HasACWordOrder 6 A b) (ha : A.IsLowerTriangular) : 5 ≤ s := by
  have floor := h.two_sided_stages (e:=0) (by decide) (fun _ _ lt => ha lt) (by decide) 1
  exact le_trans (by decide) floor

example (h : HasACWordOrder 6 A b) (ha : ∀ i j, i ≤ j → A i j = 0) : 7 ≤ s := by
  have floor := h.two_sided_stages (e:=1) (by decide) (fun i j lt => ha i j (Nat.le_of_lt_succ lt)) (by decide) 1
  exact le_trans (by decide) floor

example (h : HasACWordOrder 5 A b) (ha : A.IsLowerTriangular) : 4 ≤ s := by
  have floor := h.two_sided_stages (e:=0) (by decide) (fun _ _ lt => ha lt) (by decide) 0
  exact le_trans (by decide) floor

example (h : HasACWordOrder 5 A b) (ha : ∀ i j, i ≤ j → A i j = 0) : 6 ≤ s := by
  have floor := h.two_sided_stages (e:=1) (by decide) (fun i j lt => ha i j (Nat.le_of_lt_succ lt)) (by decide) 1
  exact le_trans (by decide) floor

example (h : HasACWordOrder 4 A b) (ha : A.IsLowerTriangular) : 3 ≤ s := by
  have floor := h.two_sided_stages (e:=0) (by decide) (fun _ _ lt => ha lt) (by decide) 0
  exact le_trans (by decide) floor

example (h : HasACWordOrder 4 A b) (ha : ∀ i j, i ≤ j → A i j = 0) : 4 ≤ s := by
  have floor := h.two_sided_stages (e:=1) (by decide) (fun i j lt => ha i j (Nat.le_of_lt_succ lt)) (by decide) 1
  exact le_trans (by decide) floor

section ConditionalDIRK
open RKResearch.Certified.Graded.Reverse Module

#check @dirkDoubleGainWordCharge
#print axioms dirkDoubleGainWordCharge
#check @HasACWordOrder.dirk_two_sided_stages_field_of_double_gain
#print axioms HasACWordOrder.dirk_two_sided_stages_field_of_double_gain

private def doubleGainFloor (p m : ℕ) : ℕ :=
  (p+1)/2 + 1 + dirkDoubleGainWordCharge m (p/2) + dirkDoubleGainWordCharge m ((p-1)/2)

example : (List.range 10).map (fun n => doubleGainFloor (11+n) 2) =
    [13,14,16,17,19,21,24,26,29,31] := by decide +kernel

variable {K : Type*} [Field K] {t : ℕ}
    {B : Matrix (Fin t) (Fin t) K} {w : Fin t → K}

/-- This check deliberately assumes the rank gains; it does not assert
the six-row obstruction or a new unconditional stage bound. -/
example (h : HasACWordOrder 256 B w) (ha : B.IsLowerTriangular)
    (step : ∀ n, 6 ≤ n → n ≤ 7 → n+7 ≤ 256 →
      finrank K (acWordZeroSpace B (n+1)) + 2 ≤ finrank K (acWordZeroSpace B (n+2)) ∧
      finrank K (primitiveBack B w n) + 2 ≤ finrank K (primitiveBack B w (n+1))) :
    1316 ≤ t := by
  have floor := h.dirk_two_sided_stages_field_of_double_gain ha (by decide) 7 step
  exact le_trans (by decide +kernel) floor

end ConditionalDIRK

section ConditionalCumulativeDIRK
open RKResearch.Certified.Graded.Reverse Module

#check @dirkCumulativeWordCharge
#print axioms dirkCumulativeWordCharge
#check @HasACWordOrder.dirk_two_sided_stages_field_of_cumulative_gain
#print axioms HasACWordOrder.dirk_two_sided_stages_field_of_cumulative_gain

private def cumulativeFloor (p m : ℕ) : ℕ :=
  (p+1)/2 + 1 + dirkCumulativeWordCharge m (p/2) + dirkCumulativeWordCharge m ((p-1)/2)

example : (List.range 7).map (fun n => cumulativeFloor (14+n) 2) =
    [18,21,23,26,28,31,33] := by decide +kernel

variable {K : Type*} [Field K] {t : ℕ}
    {B : Matrix (Fin t) (Fin t) K} {w : Fin t → K}

/-- The grade-five to grade-seven credit is supplied as a single block. -/
example (h : HasACWordOrder 256 B w) (ha : B.IsLowerTriangular)
    (block : finrank K (acWordZeroSpace B 5) + 3 ≤ finrank K (acWordZeroSpace B 7) ∧
      (15 ≤ 256 → finrank K (primitiveBack B w 4) + 3 ≤ finrank K (primitiveBack B w 6)))
    (step : ∀ n, 6 ≤ n → n ≤ 7 → n+2 ≤ 256/2 →
      finrank K (acWordZeroSpace B (n+1)) + 2 ≤ finrank K (acWordZeroSpace B (n+2)) ∧
      finrank K (primitiveBack B w n) + 2 ≤ finrank K (primitiveBack B w (n+1))) :
    1318 ≤ t := by
  have floor := h.dirk_two_sided_stages_field_of_cumulative_gain ha (by decide) 7 block step
  exact le_trans (by decide +kernel) floor

/-- At order fourteen only the forward end reaches grade seven, and no
later double step is needed. -/
example (h : HasACWordOrder 14 B w) (ha : B.IsLowerTriangular)
    (front : finrank K (acWordZeroSpace B 5) + 3 ≤ finrank K (acWordZeroSpace B 7)) :
    18 ≤ t := by
  have floor := h.dirk_two_sided_stages_field_of_cumulative_gain ha
    (by decide) 2 ⟨front, fun impossible => by omega⟩ (fun _ lo _ cut => by omega)
  exact le_trans (by decide +kernel) floor

end ConditionalCumulativeDIRK
