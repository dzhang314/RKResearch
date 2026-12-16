module

public import RKCert.ReviewedNative.Chronological.DIRKWordThirdGainClosed
public import RKCert.ReviewedNative.Chronological.WordRankCoefficient
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

public section

/-! # The uniform finite coefficient from the two-slack DIRK ledger -/

namespace RKResearch.Certified.Graded.Chronological

private def coefficientFloor (p : ℕ) : ℕ :=
  if p<4 then (p+1)/2
  else if p<12 then
    (p+1)/2+1+wordRankCharge 0 1 (p/2)+wordRankCharge 0 1 ((p-1)/2)
  else
    (p+1)/2+1+dirkTwoSlackWordCharge 23 (p/2)+dirkTwoSlackWordCharge 23 ((p-1)/2)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
private theorem coefficientFloor_checked :
    ∀ n : Fin 2304, 3646^2*n.val^3≤498^3*(coefficientFloor n.val)^2 := by
  decide +kernel

/-- This is an equality for the numerical ledger, not a tableau. -/
theorem dirk_two_slack_ledger_order498 :
    (498+1)/2+1+dirkTwoSlackWordCharge 23 (498/2)+dirkTwoSlackWordCharge 23 ((498-1)/2)=3646 := by
  decide

/-- Above the finite check, the corrected square bound alone is
strictly stronger than the new uniform coefficient. -/
private theorem coefficient_tail {p s : ℕ} (hp : 2304≤p)
    (corrected : 16*p^3<(12*s+3*p)^2) : 3646^2*p^3≤498^3*s^2 := by
  let z := p^3
  let x := 64*s
  let y := 192*p
  have large : 441*z≤x^2 := by
    by_contra! small
    have sy : y^2≤16*z := by
      calc
        _ = (16*2304)*p^2 := by dsimp only [y]; ring
        _ ≤ (16*p)*p^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hp)
        _ = _ := by dsimp only [z]; ring
    have sq : (x*y)^2≤(84*z)^2 := by
      calc
        _ = x^2*y^2 := by ring
        _ ≤ (441*z)*(16*z) := Nat.mul_le_mul small.le sy
        _ = _ := by ring
    have prod : x*y≤84*z := (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp sq
    have bound : (12*x+y)^2≤16*z*64^2 := by
      rw [show (12*x+y)^2=144*x^2+24*(x*y)+y^2 by ring]
      omega
    have lt : 16*z*64^2<(12*x+y)^2 := by
      calc
        _ < (12*s+3*p)^2*64^2 := Nat.mul_lt_mul_of_pos_right corrected (by decide)
        _ = _ := by dsimp only [x,y]; ring
    exact (not_lt_of_ge bound) lt
  have num : 64^2*3646^2≤441*498^3 := by decide
  have scaled : (3646^2*p^3)*64^2≤(498^3*s^2)*64^2 := by
    calc
      _ = (64^2*3646^2)*z := by dsimp only [z]; ring
      _ ≤ (441*498^3)*z := Nat.mul_le_mul_right z num
      _ = 498^3*(441*z) := by ring
      _ ≤ 498^3*x^2 := Nat.mul_le_mul_left _ large
      _ = _ := by dsimp only [x]; ring
  exact Nat.le_of_mul_le_mul_right scaled (by decide)

private theorem coefficientFloor_paid
    {R : Type*} [CommRing R] [Nontrivial R] {p s : ℕ}
    {A : Matrix (Fin s) (Fin s) R} {b : Fin s → R}
    (h : HasACWordOrder p A b) (ha : A.IsLowerTriangular) (hp : 0<p) :
    coefficientFloor p≤s := by
  by_cases tiny : p<4
  · rw [coefficientFloor,ite_eq_left tiny]
    by_contra! absent
    have sq := Nat.pow_le_pow_left (show s≤(p+1)/2-1 by omega) 2
    have old := h.dirk_stage_coefficient ha hp
    rcases (show p=1 ∨ p=2 ∨ p=3 by omega) with rfl|rfl|rfl <;>
      simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceSub,Nat.reducePow,Nat.reduceMul] at sq old <;>
      omega
  by_cases early : p<12
  · rw [coefficientFloor,ite_eq_right tiny,ite_eq_left early]
    exact h.two_sided_stages (e := 0) (by decide) (fun i j ij => ha ij) (by omega) 1
  · rw [coefficientFloor,ite_eq_right tiny,ite_eq_right early]
    exact dirk_two_sided_stages_with_native_two_slack ha h (by omega) 23

end RKResearch.Certified.Graded.Chronological

namespace RKResearch.Certified.Graded

/-- The full two-slack word ledger gives the finite coefficient
3646 / 498^(3/2) at every positive order, over any nonzero
commutative unital ring. The conclusion is an exact natural
inequality; it does not assume ordered coefficients. -/
theorem HasACWordOrder.dirk_stage_coefficient_two_slack
    {R : Type*} [CommRing R] [Nontrivial R] {p s : ℕ}
    {A : Matrix (Fin s) (Fin s) R} {b : Fin s → R}
    (h : HasACWordOrder p A b) (ha : A.IsLowerTriangular) (hp : 0<p) :
    3646^2*p^3≤498^3*s^2 := by
  by_cases tail : 2304≤p
  · exact Chronological.coefficient_tail tail (h.dirk_stage_coefficient_corrected ha hp)
  have check := Chronological.coefficientFloor_checked ⟨p,by omega⟩
  exact check.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Chronological.coefficientFloor_paid h ha hp) 2))

end RKResearch.Certified.Graded

namespace RKResearch

/-- Ordinary order implies the same two-slack coefficient bound. -/
theorem HasOrder.dirk_stage_coefficient_two_slack
    {R : Type*} [CommRing R] [Nontrivial R] {p s : ℕ}
    {A : Matrix (Fin s) (Fin s) R} {b : Fin s → R}
    (h : HasOrder p A b) (ha : A.IsLowerTriangular) (hp : 0<p) :
    3646^2*p^3≤498^3*s^2 :=
  Certified.Graded.HasACWordOrder.dirk_stage_coefficient_two_slack (fun t _ ht => h t ht) ha hp

end RKResearch
