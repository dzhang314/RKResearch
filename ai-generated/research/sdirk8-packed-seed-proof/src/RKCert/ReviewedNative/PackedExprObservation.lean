module

public import RKCert.ReviewedNative.PackedResidueProduct

@[expose] public section

namespace RKResearch.Certified.IntegerPolyRootReplay.PackedExprObservation

open PackedResidueProduct

/-- A shift-based evaluator for the existing algebraic packing expression. -/
def readPacked (w : Nat) : Packing.Expr → Int
  | .atom p => pack w p
  | .plus a b => readPacked w a + readPacked w b
  | .minus a b => readPacked w a - readPacked w b
  | .times a b => readPacked w a * readPacked w b
  | .coeff k a => k * readPacked w a

theorem readPacked_eq (w : Nat) (p : Packing.Expr) :
    readPacked w p = Packing.read ((2^w : Nat) : Int) p := by
  induction p <;> simp_all only [readPacked, Packing.read, pack_eq_eval, Int.cast_id]

def check (w : Nat) (P : ZP) (p : Packing.Expr) (q r : ZP) (k : Int) : Prop :=
  (readPacked w p - k * pack w r = pack w P * pack w q) ∧
    (Packing.bound p + k.natAbs * Packing.norm r + Packing.norm P * Packing.norm q < 2^w)

/-- Reuse the existing coefficient-bound soundness proof for several products
in a small observation. The candidate quotient and scale are not trusted. -/
theorem eval_at_root {K : Type*} [CommRing K] {x : K}
    {w : Nat} {P : ZP} {p : Packing.Expr} {q r : ZP} {k : Int}
    (root : eval P x = 0) (paid : check w P p q r k) :
    Packing.read x p = (k : K) * eval r x := by
  let e : Packing.Expr := .minus p (.coeff k (.atom r))
  have hp : Packing.read ((2^w : Nat) : Int) e =
      eval P ((2^w : Nat) : Int) * eval q ((2^w : Nat) : Int) := by
    simpa only [e, Packing.read, readPacked_eq, pack_eq_eval, Int.cast_id] using paid.1
  have hb : Packing.bound e + Packing.norm P * Packing.norm q < 2^w := paid.2
  exact sub_eq_zero.mp (Packing.quotient_from_packed x root hp hb)

end RKResearch.Certified.IntegerPolyRootReplay.PackedExprObservation
