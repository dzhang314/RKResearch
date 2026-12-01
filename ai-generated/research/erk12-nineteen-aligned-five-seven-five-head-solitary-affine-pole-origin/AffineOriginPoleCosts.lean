module
public import Init

@[expose] public section

namespace ERK12.FiveHeadAffineOriginPole

theorem rationalRoom : 11 + 9 - 7 = 13 := by decide

theorem gradeCosts :
    4 + 1 = 5 ∧ 5 + 1 = 6 ∧ 1 + 1 + 1 = 3 ∧ 5 + 6 = 11 := by decide

theorem ordinaryPoleDecay : 14 + 3 = (1 + 1) * 2 + 13 := by decide

theorem activeCut (active raw honest other : Nat)
    (sum : active + raw + honest + other = 19)
    (hA : 14 ≤ active) (hR : 2 ≤ raw) (hH : 3 ≤ honest) :
    active = 14 ∧ raw = 2 ∧ honest = 3 ∧ other = 0 := by omega

theorem strictLatest {n : Nat} (i : Fin n) (q : Fin n → Int)
    (A : Fin n → Fin n → Int)
    (hstrict : ∀ j k, j.val ≤ k.val → A j k = 0)
    (hlatest : ∀ j, i.val < j.val → q j = 0) (j : Fin n) :
    q j * A j i = 0 := by
  by_cases h : j.val ≤ i.val
  · rw [hstrict j i h, Int.mul_zero]
  · have hj : i.val < j.val := by omega
    rw [hlatest j hj, Int.zero_mul]

end ERK12.FiveHeadAffineOriginPole
