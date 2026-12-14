module

public import RKCert.ReviewedNative.IntegerPolyPacking
import all RKCert.ReviewedNative.IntegerPolyGridObservation

@[expose] public section

/-! A grid observation reads a whole expression without evaluating its
coefficient lists. Only the proof uses the synthetic quotient over ℤ. -/
namespace RKResearch.Certified.IntegerPolyRootReplay.ExprGridObservation

open Packing (Expr)

/-- Structural length budget. The right factor is padded to at least
one coefficient because the list product shifts even its empty tail. -/
def budget : Expr → Nat
  | .atom p => p.length
  | .plus p q | .minus p q => max (budget p) (budget q)
  | .times p q => budget p + max (budget q) 1 - 1
  | .coeff _ p => budget p

theorem data_length_le (p : Expr) : (Packing.data p).length ≤ budget p := by
  induction p with
  | atom p => exact le_rfl
  | plus p q hp hq =>
    rw [Packing.data, GridObservation.length_add, budget]
    exact max_le_max hp hq
  | minus p q hp hq =>
    rw [Packing.data, GridObservation.length_sub, budget]
    exact max_le_max hp hq
  | times p q hp hq =>
    rw [Packing.data, budget]
    exact (GridObservation.length_mul_le _ _).trans
      (Nat.sub_le_sub_right (Nat.add_le_add hp (max_le_max hq le_rfl)) 1)
  | coeff k p hp =>
    simpa only [Packing.data, scale, List.length_map, budget] using hp

def check (p : Expr) (nodes : List Int) : Bool :=
  nodes.all (fun z => decide (Packing.read z p = 0))

theorem check_append (p : Expr) (xs ys : List Int) :
    check p (xs ++ ys) = (check p xs && check p ys) := by
  unfold check
  rw [List.all_append]

theorem eval_zero {K : Type*} [CommRing K] (x : K) {p : Expr} {nodes : List Int}
    (distinct : nodes.Nodup) (size_ok : budget p ≤ nodes.length)
    (paid : check p nodes = true) : Packing.read x p = 0 := by
  rw [← Packing.data_eval]
  refine GridObservation.eval_zero_of_int_grid nodes _ distinct
    ((data_length_le p).trans size_ok) ?_ x
  intro a ha
  rw [Packing.data_eval]
  exact of_decide_eq_true (List.all_eq_true.mp paid a ha)

/-- The same normalized equation as PackedExprObservation.check, with
a length budget and several small integer points instead of a norm bound. -/
def residual (P : ZP) (p : Expr) (q r : ZP) (k : Int) : Expr :=
  .minus (.minus p (.coeff k (.atom r))) (.times (.atom P) (.atom q))

theorem eval_at_root {K : Type*} [CommRing K] {x : K} {P : ZP}
    {p : Expr} {q r : ZP} {k : Int} {nodes : List Int} (root : eval P x = 0)
    (distinct : nodes.Nodup) (size_ok : budget (residual P p q r k) ≤ nodes.length)
    (paid : check (residual P p q r k) nodes = true) :
    Packing.read x p = (k : K) * eval r x := by
  have h := eval_zero x distinct size_ok paid
  apply sub_eq_zero.mp
  simpa only [residual, Packing.read, root, zero_mul, sub_zero] using h

end RKResearch.Certified.IntegerPolyRootReplay.ExprGridObservation
