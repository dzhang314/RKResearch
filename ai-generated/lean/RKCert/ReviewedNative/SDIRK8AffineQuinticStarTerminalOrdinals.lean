module

public import Mathlib.Tactic.Ring

/-! Terminal derivative and literal ordinate cross-multiplications for the
strict SDIRK8 actual-silent-eighth rational chart. -/

@[expose] public section
namespace RKCert.ReviewedNative.SDIRK8AffineQuinticStarTerminalOrdinals

variable {R : Type*} [CommRing R] [IsDomain R]

/-- Equal true ordinary terminal/penultimate weights and the paid actual
amplitude comparison imply the terminal derivative equation. -/
theorem terminalDerivative (μ b k hC hX dC dX tC tX : R)
    (hm : μ ≠ 0)
    (hc : b * hC * dC = μ * tC) (hx : b * hX * dX = μ * tX)
    (hk : 2 * hC = k * hX) :
    k * tX * dC = 2 * tC * dX := by
  have h : μ * (k * tX * dC - 2 * tC * dX) = 0 := by
    calc
      μ * (k * tX * dC - 2 * tC * dX) =
          k * dC * (μ * tX) - 2 * dX * (μ * tC) := by ring
      _ = b * dC * dX * (k * hX - 2 * hC) := by rw [← hc, ← hx]; ring
      _ = 0 := by rw [hk]; ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hm)

/-- Replace the genuine fifth amplitude deficit using the paid tap. Both
cancelled quantities are actual distinct-clock pads, not residue pivots. -/
theorem ordinalFifth (e gap u v δ r lY lS sec : R)
    (he : e ≠ 0) (hg : gap ≠ 0)
    (hTap : u * δ = e * gap * v)
    (hOrd : e * lY = δ * r)
    (hDiff : lY - lS = gap * sec)
    (hFourth : lS = 0) :
    u * sec = v * r := by
  have hSec : lY = gap * sec := by simpa [hFourth] using hDiff
  have h : (e * gap) * (u * sec - v * r) = 0 := by
    calc
      (e * gap) * (u * sec - v * r) = u * (e * lY) - (e * gap * v) * r := by
        rw [hSec]; ring
      _ = 0 := by rw [hOrd, ← hTap]; ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (mul_ne_zero he hg))

#print axioms terminalDerivative
#print axioms ordinalFifth
end RKCert.ReviewedNative.SDIRK8AffineQuinticStarTerminalOrdinals
