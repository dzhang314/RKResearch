module

public import Init

/-! Portable scalar mirrors for the reciprocal fixed-peg cofactor.
The polynomial/source valuation decisions are replayed separately. -/

@[expose] public section
namespace RKCert.Portable.SDIRK8StarCubicFixedPegReciprocalCleared

theorem reciprocalOrdinaryTerminalPegCleared
    (g lam h v ell r : Int) (hg : g ≠ 0) (hh : h = g * lam)
    (hs : h * r + g * v * ell = 0) :
    lam * r + v * ell = 0 := by
  rw [hh, Int.mul_assoc g lam r, Int.mul_assoc g v ell, ← Int.mul_add] at hs
  exact (Int.mul_eq_zero.mp hs).resolve_left hg

theorem reciprocalOrdinaryPenultimatePegCleared
    (g lam h k v ell r : Int) (hg : g ≠ 0) (hh : 2 * h = k * g * lam)
    (hs : h * r + g * v * ell = 0) :
    k * lam * r + 2 * v * ell = 0 := by
  have he : g * (k * lam * r + 2 * v * ell) =
      2 * (h * r + g * v * ell) := by
    rw [Int.mul_add, Int.mul_add]
    have ex : g * (k * lam * r) = (k * g * lam) * r := by ac_rfl
    have ey : g * (2 * v * ell) = 2 * (g * v * ell) := by ac_rfl
    rw [ex, ey, ← hh, Int.mul_assoc 2 h r]
  rw [hs] at he
  exact (Int.mul_eq_zero.mp (by simpa using he)).resolve_left hg

theorem reciprocalDerivativeAtZeroCleared
    (delta lam jx jc extra : Int)
    (hd : delta ≠ 0) (hl : lam = 0)
    (he : (4 * delta) * (jc - jx) + lam * extra = 0) :
    jc = jx := by
  have h4 : 4 * delta ≠ 0 := fun h =>
    (Int.mul_eq_zero.mp h).elim (by decide) hd
  have hp : (4 * delta) * (jc - jx) = 0 := by simpa [hl] using he
  have hw := (Int.mul_eq_zero.mp hp).resolve_left h4
  omega

theorem reciprocalNodalScaleCleared
    (d v ell lam s0 s1 r p : Int) (hs : s0 = lam * s1)
    (hp : p = lam * r) (hd : d = v * v * ell + s0 * r) :
    d = v * v * ell + s1 * p := by
  rw [hd, hs, hp]
  ac_rfl

#print axioms reciprocalOrdinaryTerminalPegCleared
#print axioms reciprocalOrdinaryPenultimatePegCleared
#print axioms reciprocalDerivativeAtZeroCleared
#print axioms reciprocalNodalScaleCleared
end RKCert.Portable.SDIRK8StarCubicFixedPegReciprocalCleared
