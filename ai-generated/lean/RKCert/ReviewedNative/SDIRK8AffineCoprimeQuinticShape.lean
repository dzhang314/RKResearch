module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Field.Defs
import Mathlib.Tactic.Ring

@[expose] public section

namespace RKCert.ReviewedNative.SDIRK8AffineCoprimeQuinticShape

open Polynomial

/-- If the continued denominator is coprime to a genuine quintic, no
polynomial multiplier of its rational profile can cancel a quartic.
This is the common algebraic independence gate behind the pure-four
and pure-five bases once the nine-site evaluations give a polynomial equality. -/
theorem rationalGraphIndependent {F : Type*} [CommRing F] [IsDomain F]
    (S P ell : F[X]) (r : F) (hs : S.natDegree=5) (hP : P.natDegree≤4)
    (hr : S.eval r ≠ 0) (h : ell*S+(X-C r)*P=0) :
    ell=0 ∧ P=0 := by
  have hev : ell.eval r*S.eval r=0 := by
    simpa [eval_add, eval_mul] using congrArg (eval r) h
  have hroot : IsRoot ell r := (mul_eq_zero.mp hev).resolve_right hr
  obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr hroot
  have hh : (X-C r)*(q*S+P)=0 := by
    rw [hq] at h
    simpa [mul_add, mul_assoc] using h
  have h0 : q*S+P=0 := (mul_eq_zero.mp hh).resolve_left (monic_X_sub_C r).ne_zero
  have hq0 : q=0 := by
    by_contra hn
    have hSn : S ≠ 0 := by
      intro he
      simp [he] at hs
    have hp : q*S = -P := by
      calc
        q*S = (q*S+P) + -P := by simp
        _ = -P := by simp [h0]
    have he := congrArg natDegree hp
    rw [natDegree_mul hn hSn, natDegree_neg, hs] at he
    omega
  constructor
  · simp [hq,hq0]
  · simpa [hq0] using h0

/-- After the actual monic pads, a degree budget bounds the remaining
literal-stage polynomial without selecting a leading pivot. -/
theorem paddedDegree {R : Type*} [CommRing R] [IsDomain R]
    (E U : R[X]) (k : ℕ) (hE : E.Monic) (h : (E*U).natDegree ≤ E.natDegree+k) :
    U.natDegree≤k := by
  by_cases hU : U=0
  · simp [hU]
  · rw [hE.natDegree_mul' hU] at h
    omega

/-- Coefficient form of the exact homogeneous Legendre cofactor. This is
the triangular divided-difference matrix, with no beta inverse. -/
theorem cofactorCoefficients {F : Type*} [Field F] [CharZero F]
    (r σ β : F) :
    let a : F := 1/2-σ;
    let b : F := β+4/63;
    let p₂ : F := -180*β;
    let p₃ : F := 2800*β*(2*r-σ-1/2);
    let p₄ : F := 2800*((r-σ)^2-β);
    -p₂/180=β ∧ (1-a)*p₂/180-p₃/2800= -2*r*β ∧
    (a/360-b/180-47/45360)*p₂+(1/5600-a/2800)*p₃+
      (b/2800-1/44100)*p₄=β*r^2 := by
  dsimp
  exact ⟨by ring, by ring, by ring⟩

end RKCert.ReviewedNative.SDIRK8AffineCoprimeQuinticShape
