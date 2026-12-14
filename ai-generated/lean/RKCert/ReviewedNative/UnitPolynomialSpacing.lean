module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-! A polynomial comparison for the shifted Legendre equation. -/
namespace RKCert.ReviewedNative.UnitPolynomialSpacing

open Polynomial

/-- Only polynomial intermediate values are needed, not completeness. -/
def DownIVT (K : Type*) [Field K] [LinearOrder K] : Prop :=
  ∀ (P : K[X]) (a b : K), a < b → 0 < P.eval a → P.eval b < 0 →
    ∃ x, a < x ∧ x < b ∧ P.IsRoot x

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- At the first zero, a positive derivative would force an earlier
zero of the quotient by the corresponding linear factor. -/
theorem exists_down_crossing (ivt : DownIVT K) {P : K[X]} {a b : K}
    (ab : a < b) (pa : 0 < P.eval a) (pb : P.eval b < 0) :
    ∃ x, a < x ∧ x < b ∧ P.IsRoot x ∧ P.derivative.eval x ≤ 0 := by
  classical
  have pn : P ≠ 0 := fun h => pa.ne' (by rw [h, eval_zero])
  let s := P.roots.toFinset.filter (fun x => a < x)
  have mem (x : K) : x ∈ s ↔ P.IsRoot x ∧ a < x := by
    simp only [s, Finset.mem_filter, Multiset.mem_toFinset, mem_roots pn]
  obtain ⟨y, ay, yb, py⟩ := ivt P a b ab pa pb
  have ys := (mem y).mpr ⟨py, ay⟩
  let x := s.min' ⟨y, ys⟩
  obtain ⟨px, ax⟩ := (mem x).mp (Finset.min'_mem s _)
  refine ⟨x, ax, (Finset.min'_le s y ys).trans_lt yb, px, le_of_not_gt ?_⟩
  intro dp
  obtain ⟨Q, eq⟩ := dvd_iff_isRoot.mpr px
  rw [eq, eval_mul, eval_sub, eval_X, eval_C] at pa
  have qa := neg_of_mul_pos_right pa (sub_neg.mpr ax).le
  have qx : 0 < Q.eval x := by
    rw [eq, derivative_mul, derivative_X_sub_C] at dp
    simpa using dp
  obtain ⟨z, az, zx, qz⟩ := ivt (-Q) a x ax
    (by rw [eval_neg]; exact neg_pos.mpr qa) (by rw [eval_neg]; exact neg_lt_zero.mpr qx)
  have ez : Q.eval z = 0 := by simpa [IsRoot] using qz
  have pz : P.IsRoot z := by
    change P.eval z = 0
    rw [eq, eval_mul, ez, mul_zero]
  exact (not_lt_of_ge (Finset.min'_le s z ((mem z).mpr ⟨pz, az⟩))) zx

/-- A and B are the distances to the two endpoints, w and z the
value and slope of the concave coefficient. All divisions are cleared. -/
private theorem trial_pos {A B w z k : K} (ap : 0 < A) (bp : 0 < B) (wp : 0 < w)
    (left : 0 ≤ z*(A*B) + A*w) (right : 0 ≤ B*w - z*(A*B))
    (gap : 21*w ≤ k*(A+B)^2) :
    0 < 2*((B-A)*(w*(B-A)) + A*B*(z*(B-A) + w*(-2))) + k*(A*B)^2 := by
  have slack := sub_nonneg.mpr gap
  have eq :
      4*(A+B)^2 * (2*((B-A)*(w*(B-A)) + A*B*(z*(B-A) + w*(-2))) + k*(A*B)^2) =
      (A+B)*((3*B-A)^2*(z*(A*B) + A*w) + (3*A-B)^2*(B*w - z*(A*B))) +
      w*(4*((B-A)^2+A*B)^2 + 3*(B-A)^4) + 4*(k*(A+B)^2-21*w)*(A*B)^2 := by ring
  refine pos_of_mul_pos_right (a := 4*(A+B)^2) ?_ (by positivity)
  rw [eq]
  positivity

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Trial U = V² where V = (X−a)(b−X), D = V′ and G = W F′.
The divisor V has already been canceled out of the Wronskian R. -/
private theorem trial_identity {W F G V D : K[X]} {k : K}
    (g : G = W * F.derivative) (ode : G.derivative = -(C k * F))
    (dv : V.derivative = D) (dd : D.derivative = -2) :
    (V * (2*(W*D)*F - V*G)).derivative =
      (2*(D*(W*D) + V*(W.derivative*D + W*(-2))) + C k * V^2) * F := by
  simp only [derivative_mul, derivative_sub, derivative_ofNat, dv, dd, ode]
  rw [g]
  ring

/-- Each closed subinterval strictly inside the unit interval satisfying
the displayed pointwise gap condition contains a root. The polynomial
need not have any prescribed degree, normalization or other known roots. -/
theorem exists_root_of_gap (ivt : DownIVT K) {F : K[X]} {k a b : K}
    (ode : (X * (1-X) * F.derivative).derivative = -(C k * F))
    (ha : 0 < a) (ab : a < b) (hb : b < 1)
    (gap : ∀ x, a < x → x < b → 21*(x*(1-x)) ≤ k*(b-a)^2) :
    ∃ x, a ≤ x ∧ x ≤ b ∧ F.IsRoot x := by
  by_contra no
  have nz {x : K} (ax : a ≤ x) (xb : x ≤ b) : F.eval x ≠ 0 :=
    fun hx => no ⟨x, ax, xb, hx⟩
  let W : K[X] := X * (1-X)
  let V : K[X] := (X-C a)*(C b-X)
  let D : K[X] := C b-X-(X-C a)
  let G := W * F.derivative
  let R := 2*(W*D)*F - V*G
  let S := R*F
  let T := 2*(D*(W*D) + V*(W.derivative*D + W*(-2))) + C k * V^2
  have dv : V.derivative = D := by
    simp only [V, D, derivative_mul, derivative_sub, derivative_X, derivative_C]
    ring
  have dd : D.derivative = -2 := by
    simp only [D, derivative_sub, derivative_X, derivative_C]
    ring
  have wr : (V * R).derivative = T * F :=
    trial_identity (W := W) (G := G) rfl ode dv dd
  have wa : 0 < a*(1-a) := mul_pos ha (sub_pos.mpr (ab.trans hb))
  have wb : 0 < b*(1-b) := mul_pos (ha.trans ab) (sub_pos.mpr hb)
  have width := sub_pos.mpr ab
  have sa : 0 < S.eval a := by
    have e : S.eval a = 2*(a*(1-a))*(b-a)*(F.eval a)^2 := by
      simp only [S, R, W, V, D, eval_mul, eval_sub, eval_ofNat, eval_X, eval_C, eval_one]
      ring
    rw [e]
    exact mul_pos (mul_pos (mul_pos zero_lt_two wa) width) (sq_pos_of_ne_zero (nz le_rfl ab.le))
  have sb : S.eval b < 0 := by
    have e : S.eval b = -(2*(b*(1-b))*(b-a)*(F.eval b)^2) := by
      simp only [S, R, W, V, D, eval_mul, eval_sub, eval_ofNat, eval_X, eval_C, eval_one]
      ring
    rw [e]
    exact neg_lt_zero.mpr (mul_pos (mul_pos (mul_pos zero_lt_two wb) width)
      (sq_pos_of_ne_zero (nz ab.le le_rfl)))
  obtain ⟨x, ax, xb, sx, down⟩ := exists_down_crossing ivt ab sa sb
  have fx := nz ax.le xb.le
  have rx : R.eval x = 0 := by
    have e : R.eval x * F.eval x = 0 := by rw [← eval_mul]; exact sx
    exact (mul_eq_zero.mp e).resolve_right fx
  have ap := sub_pos.mpr ax
  have bp := sub_pos.mpr xb
  have tp : 0 < T.eval x := by
    have dw : W.derivative = 1-X-X := by
      simp only [W, derivative_mul, derivative_sub, derivative_one, derivative_X]
      ring
    dsimp only [T]
    rw [dw]
    simp only [W, D, V, eval_mul, eval_add, eval_sub, eval_neg, eval_ofNat, eval_pow,
      eval_X, eval_C, eval_one]
    apply trial_pos ap bp (mul_pos (ha.trans ax) (sub_pos.mpr (xb.trans hb)))
    · rw [show (1-x-x)*((x-a)*(b-x)) + (x-a)*(x*(1-x)) =
          (x-a)*(b*(1-b)+(b-x)^2) by ring]
      exact mul_nonneg ap.le (add_nonneg wb.le (sq_nonneg _))
    · rw [show (b-x)*(x*(1-x)) - (1-x-x)*((x-a)*(b-x)) =
          (b-x)*(a*(1-a)+(x-a)^2) by ring]
      exact mul_nonneg bp.le (add_nonneg wa.le (sq_nonneg _))
    · rw [show x-a+(b-x) = b-a by ring]
      exact gap x ax xb
  have vx : 0 < V.eval x := by simpa [V] using mul_pos ap bp
  have e : V.eval x * R.derivative.eval x = T.eval x * F.eval x := by
    simpa only [derivative_mul, eval_add, eval_mul, rx, mul_zero, zero_add] using
      congrArg (Polynomial.eval x) wr
  have up : 0 < V.eval x * S.derivative.eval x := by
    change 0 < V.eval x * (R*F).derivative.eval x
    simp only [derivative_mul, eval_add, eval_mul, rx, zero_mul, add_zero]
    rw [← mul_assoc, e, mul_assoc, ← pow_two]
    exact mul_pos tp (sq_pos_of_ne_zero fx)
  exact (not_lt_of_ge down) (pos_of_mul_pos_right up vx.le)

end RKCert.ReviewedNative.UnitPolynomialSpacing
