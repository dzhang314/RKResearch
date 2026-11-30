module

public import Init

/-! Stock Lean integer mirrors for the cleared star cubic fourth/fifth
sum and the actual sixth's paid nonzero amplitude slope. -/

@[expose] public section
namespace RKCert.Portable.SDIRK8StarCubicSixthCleared

theorem starCubicPairSumCleared
    (a b s y : Int) (hsy : y - s ≠ 0)
    (h : (y - s) * (a * (s + y) + b) = 0) :
    a * (s + y) + b = 0 :=
  (Int.mul_eq_zero.mp h).resolve_left hsy

theorem actualSixthAmplitudeSlopeCleared
    (e m h hc pad : Int) (hpaid : e * h = m)
    (hpoly : e * hc - m = pad) (hp : pad ≠ 0) :
    e ≠ 0 ∧ h ≠ hc := by
  constructor
  · intro hz
    have hm : m = 0 := by simpa [hz] using hpaid.symm
    exact hp (by simpa [hz, hm] using hpoly.symm)
  · intro he
    have hval : e * hc = m := by simpa [he] using hpaid
    exact hp (by simpa [hval] using hpoly.symm)

#print axioms starCubicPairSumCleared
#print axioms actualSixthAmplitudeSlopeCleared
end RKCert.Portable.SDIRK8StarCubicSixthCleared
