module

public import Init

/-! Cleared scalar mirrors for the genuine cubic-star sixth pad.
These do not assume the actual sixth amplitude or numerator is nonzero. -/

@[expose] public section
namespace RKCert.Portable.SDIRK8StarCubicFullPairCleared

theorem actualSixthPadCancellationCleared
    (g4 e h h4 c f j pad : Int)
    (hp : pad ≠ 0)
    (hpaid : g4 * e * (h - h4) = -(c * pad))
    (hread : f * (h - h4) = pad * j) :
    g4 * e * j + c * f = 0 := by
  have et : g4 * e * (h - h4) * f = -(c * pad) * f :=
    congrArg (fun x => x * f) hpaid
  have eLeft : g4 * e * (h - h4) * f = g4 * e * (f * (h - h4)) := by
    ac_rfl
  rw [eLeft, hread] at et
  have eP : g4 * e * (pad * j) = pad * (g4 * e * j) := by ac_rfl
  have eC : c * pad * f = pad * (c * f) := by ac_rfl
  rw [eP, Int.neg_mul, eC] at et
  have ex : pad * (g4 * e * j + c * f) = 0 := by rw [Int.mul_add, et]; omega
  exact (Int.mul_eq_zero.mp ex).resolve_left hp

theorem trueSignedOrdinarySixthCleared
    (t q h e m signed : Int)
    (hzero : t = 0 → h = 0)
    (hp : t * (q * t + h * signed) = 0)
    (he : e * h = m) :
    e * q * t + m * signed = 0 := by
  cases Int.mul_eq_zero.mp hp with
  | inl ht =>
    have hh : h = 0 := hzero ht
    have hm : m = 0 := by simpa [hh] using he.symm
    simp [ht, hm]
  | inr br =>
    have en : e * (q * t + h * signed) = 0 := by rw [br]; simp
    rw [Int.mul_add, ← Int.mul_assoc, ← Int.mul_assoc, he] at en
    exact en

#print axioms actualSixthPadCancellationCleared
#print axioms trueSignedOrdinarySixthCleared
end RKCert.Portable.SDIRK8StarCubicFullPairCleared
