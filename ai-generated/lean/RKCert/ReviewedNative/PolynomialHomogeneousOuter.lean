module

public import RKCert.ReviewedNative.PolynomialTwoCoefficientProjection
import Mathlib.Tactic.Ring

@[expose] public section

namespace RKResearch.Certified.IntegerPolyRootReplay.Packing.Bivariate

def exprPow (p : Expr) : ℕ → Expr
  | 0 => .atom [1]
  | n+1 => .times (exprPow p n) p

theorem exprPow_read {R : Type*} [CommRing R] (g : R) (p : Expr) (n : ℕ) :
    read g (exprPow p n) = (read g p)^n := by
  induction n with
  | zero => simp [exprPow,read,IntegerPolyRootReplay.eval]
  | succ n ih => rw [exprPow,read,ih,pow_succ]

/-- Evaluate a bivariate polynomial at a projective second coordinate. The exponent
is its coefficient-list length; an extra common denominator factor is harmless. -/
def numerator (n d : Expr) : Outer → Expr
  | [] => .atom []
  | a::as => .plus (.times (exprPow d (as.length+1)) a) (.times n (numerator n d as))

theorem numerator_read {R : Type*} [CommRing R] (g v : R) (n d : Expr) (p : Outer)
    (present : read g d * v = read g n) :
    read g (numerator n d p) = (read g d)^p.length * value g v p := by
  induction p with
  | nil => simp [numerator,read,IntegerPolyRootReplay.eval,value]
  | cons a p ih =>
    simp only [numerator,read,List.length_cons,exprPow_read,ih,value,← present,pow_succ]
    ring

end RKResearch.Certified.IntegerPolyRootReplay.Packing.Bivariate
