module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! A checked quotient and remainder certificate suffices for a
padded resultant step over any commutative ring. A monic factor
also permits exact candidate reads in rings with zero divisors. -/
namespace RKResearch.Certified.PolynomialPaddedEuclidean
open Polynomial

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Euclidean resultant recurrence, with all sizes explicit.
No nonzero coefficient or division in the coefficient ring is needed. -/
theorem resultant_euclidean_step (f g q r : R[X]) (m n d : ℕ)
    (identity : f=r+g*q) (gBound : g.natDegree≤n)
    (qBound : q.natDegree+n≤m) (rBound : r.natDegree≤d) (dm : d≤m) :
    resultant f g m n=
      (-1:R)^(m*n)*(g.coeff n)^(m-d)*resultant g r n d := by
  have cap : d+(m-d)=m:=by omega
  have sign : n*(m-d)+d*n=m*n := by
    rw [Nat.mul_comm n (m-d),←Nat.add_mul,Nat.sub_add_cancel dm]
  calc
    resultant f g m n=resultant r g m n := by
      rw [identity,resultant_add_mul_left r g q m n qBound gBound]
    _=resultant r g (d+(m-d)) n:=by rw [cap]
    _=(-1:R)^(n*(m-d))*(g.coeff n)^(m-d)*resultant r g d n :=
      resultant_add_left_deg r g d n (m-d) rBound
    _=(-1:R)^(n*(m-d)+d*n)*(g.coeff n)^(m-d)*resultant g r n d := by
      rw [resultant_comm r g d n,pow_add]
      ring
    _=_:=by rw [sign]

/-- A candidate is the canonical monic quotient if the exact
multiplication identity holds. No field or regularity of other
coefficients is assumed. -/
theorem monic_quotient_read (p d q : R[X]) (monic : d.Monic)
    (identity : p=d*q) : p /ₘ d=q := by
  rw [identity,mul_divByMonic_cancel_left _ monic]

/-- Check the multiplication identity after coefficientwise
specialization, without computing the original monic division. -/
theorem mapped_monic_quotient_read (f : R→+*S) (p d : R[X]) (q : S[X])
    (monic : d.Monic) (identity : p.map f=d.map f*q) :
    (p /ₘ d).map f=q := by
  rw [map_divByMonic f monic,identity,mul_divByMonic_cancel_left _ (monic.map f)]

end RKResearch.Certified.PolynomialPaddedEuclidean
