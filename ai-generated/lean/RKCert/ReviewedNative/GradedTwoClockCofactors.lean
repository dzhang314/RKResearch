module

public import RKCert.ReviewedNative.GradedTwoClockMiddlePencil
public import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Recover the two central clocks in physical order

The mixed determinant conditions alone guarantee that both clock divisors
survive whenever the strict first entry and the mass determinant do. The
ordered identification uses the actual one-edge factorization. -/

namespace RKResearch.Certified.GradedPathHeight.MiddlePencil

variable {K : Type*} [CommRing K]

def colCross (t a : Two K) := t false false * a false true - t false true * a false false
def rowCross (t a : Two K) := t false false * a true false - t true false * a false false

structure ClockCoordinates (x y : K) (m c t : Two K) : Prop where
  column : colCross t c = y * colCross t m
  row : rowCross t c = x * rowCross t m

/-- The product is minus a square times the mass determinant; no individual
matrix entry needs to be inverted to establish the identity. -/
theorem cross_product {m c t : Two K} (h : Gates m c t) :
    colCross t m * rowCross t m + t false false ^ 2 * detTwo m = 0 := by
  calc
    _ = m false false * t false false * polar m t - (m false false)^2 * detTwo t := by
      unfold colCross rowCross detTwo polar
      ring
    _ = 0 := by rw [h.mixedMass, h.strict, mul_zero, mul_zero, sub_zero]

theorem nonzero_crosses [IsDomain K] {m c t : Two K} (h : Gates m c t)
    (head : t false false ≠ 0) (mass : detTwo m ≠ 0) :
    colCross t m ≠ 0 ∧ rowCross t m ≠ 0 := by
  have nz : colCross t m * rowCross t m ≠ 0 := by
    intro zero
    have e := cross_product h
    rw [zero, zero_add] at e
    exact mul_ne_zero (pow_ne_zero _ head) mass e
  exact ⟨fun z => nz (by rw [z,zero_mul]), fun z => nz (by rw [z,mul_zero])⟩

theorem ordered_fractions {F : Type*} [Field F] {x y : F} {m c t : Two F}
    (coord : ClockCoordinates x y m c t) (h : Gates m c t)
    (head : t false false ≠ 0) (mass : detTwo m ≠ 0) :
    x = rowCross t c / rowCross t m ∧ y = colCross t c / colCross t m := by
  obtain ⟨col,row⟩ := nonzero_crosses h head mass
  exact ⟨(eq_div_iff row).mpr coord.row.symm,(eq_div_iff col).mpr coord.column.symm⟩

open scoped Matrix
variable {I : Type*} [Fintype I] [DecidableEq I] {N : Matrix I I K} {b : I → K} {height : ℕ}

theorem coordinates_on_two_levels (D : Profile N b height) {k : ℕ} {i j : I}
    (left : D.Alone k i) (right : D.Alone (k+1) j)
    (c : I→K) (r e : Bool→I→K) (hr : ∀s,D.Row (k+1) (r s)) (he : ∀s,D.Col k (e s)) :
    ClockCoordinates (c i) (c j) (massRead r e) (clockRead c r e) (hopRead N r e) := by
  have m (a u : Bool) : massRead r e a u = r a i * e u i + r a j * e u j :=
    D.adjacent_dot left right (hr a) (he u)
  have ccol (u : Bool) : D.Col k (fun s => c s * e u s) := by
    intro s hs nz
    exact he u s hs (fun z => nz (by change c s * e u s = 0; rw [z,mul_zero]))
  have clock (a u : Bool) : clockRead c r e a u = r a i*(c i*e u i) + r a j*(c j*e u j) :=
    D.adjacent_dot left right (hr a) (ccol u)
  have strict (a u : Bool) : hopRead N r e a u = r a j*(N j i*e u i) := by
    simpa only [hopRead,pow_one] using D.two_cut (n:=1) rfl left right (hr a) (he u)
  constructor <;> simp only [colCross,rowCross,strict,clock,m] <;> ring

end RKResearch.Certified.GradedPathHeight.MiddlePencil
