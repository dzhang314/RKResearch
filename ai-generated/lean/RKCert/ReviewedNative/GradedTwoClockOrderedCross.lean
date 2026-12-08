module

public import RKCert.ReviewedNative.GradedTwoClockCofactors
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Tactic.Ring

@[expose] public section

/-! Recover the two physical middle clocks from every ordered pair of
cross coordinates. The strict and the mass/clock factors may use
different columns (or different rows). No particular entry needs to
survive reduction, and homogeneous rescalings preserve the fits. -/
namespace RKResearch.Certified.GradedPathHeight.MiddlePencil

variable {K : Type*} [CommRing K]

def rowCrossAt (t a : Two K) (i j : Bool) : K :=
  t false i * a true j - t true i * a false j

def colCrossAt (t a : Two K) (i j : Bool) : K :=
  t i false * a j true - t i true * a j false

structure OrderedCrossCoordinates (x y : K) (m c t : Two K) : Prop where
  column : ∀ i j : Bool, colCrossAt t c i j = y * colCrossAt t m i j
  row : ∀ i j : Bool, rowCrossAt t c i j = x * rowCrossAt t m i j

theorem OrderedCrossCoordinates.head {x y : K} {m c t : Two K}
    (h : OrderedCrossCoordinates x y m c t) : ClockCoordinates x y m c t :=
  ⟨h.column false false, h.row false false⟩

open scoped Matrix
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {N : Matrix I I K} {b : I → K} {height : ℕ}

/-- The same one-edge factorization as the original fixed crosses,
without requiring the two chosen columns or rows to coincide. -/
theorem ordered_coordinates_on_two_levels (D : Profile N b height) {k : ℕ} {i j : I}
    (left : D.Alone k i) (right : D.Alone (k+1) j)
    (c : I → K) (r e : Bool → I → K)
    (hr : ∀ s, D.Row (k+1) (r s)) (he : ∀ s, D.Col k (e s)) :
    OrderedCrossCoordinates (c i) (c j)
      (massRead r e) (clockRead c r e) (hopRead N r e) := by
  have m (a u : Bool) : massRead r e a u = r a i * e u i + r a j * e u j :=
    D.adjacent_dot left right (hr a) (he u)
  have ccol (u : Bool) : D.Col k (fun s => c s * e u s) := by
    intro s hs nz
    exact he u s hs (fun z => nz (by change c s * e u s = 0; rw [z,mul_zero]))
  have clock (a u : Bool) : clockRead c r e a u = r a i*(c i*e u i) + r a j*(c j*e u j) :=
    D.adjacent_dot left right (hr a) (ccol u)
  have strict (a u : Bool) : hopRead N r e a u = r a j*(N j i*e u i) := by
    simpa only [hopRead,pow_one] using D.two_cut (n:=1) rfl left right (hr a) (he u)
  constructor
  · intro a d
    simp only [colCrossAt,strict,clock,m]
    ring
  · intro a d
    simp only [rowCrossAt,strict,clock,m]
    ring

/-- Separate strict and ordinary global multipliers, and arbitrary shared
row/column multipliers. These include zero multipliers. -/
def orderedScaleTable (k : K) (r s : Bool → K) (a : Two K) : Two K :=
  fun i j => k * r i * s j * a i j

theorem rowCrossAt_scale (t a : Two K) (k l : K) (r s : Bool → K) (i j : Bool) :
    rowCrossAt (orderedScaleTable k r s t) (orderedScaleTable l r s a) i j =
      (k*l*r false*r true*s i*s j) * rowCrossAt t a i j := by
  unfold rowCrossAt orderedScaleTable
  ring

theorem colCrossAt_scale (t a : Two K) (k l : K) (r s : Bool → K) (i j : Bool) :
    colCrossAt (orderedScaleTable k r s t) (orderedScaleTable l r s a) i j =
      (k*l*r i*r j*s false*s true) * colCrossAt t a i j := by
  unfold colCrossAt orderedScaleTable
  ring

theorem OrderedCrossCoordinates.scale {x y : K} {m c t : Two K}
    (h : OrderedCrossCoordinates x y m c t) (k l : K) (r s : Bool → K) :
    OrderedCrossCoordinates x y (orderedScaleTable l r s m) (orderedScaleTable l r s c)
      (orderedScaleTable k r s t) := by
  constructor
  · intro i j
    simp only [colCrossAt_scale,h.column]
    ring
  · intro i j
    simp only [rowCrossAt_scale,h.row]
    ring

/-- Removing a nonzero strict-table multiplier is valid before residue.
In particular, maximal-coordinate normalization can use this lemma
even if every unnormalized strict entry reduces to zero. -/
theorem ordered_coordinates_of_strict_scale [IsDomain K] {x y k : K} {m c t : Two K}
    (live : k ≠ 0) (h : OrderedCrossCoordinates x y m c (fun i j => k*t i j)) :
    OrderedCrossCoordinates x y m c t := by
  have col (a : Two K) (i j : Bool) :
      colCrossAt (fun p q => k*t p q) a i j = k*colCrossAt t a i j := by
    unfold colCrossAt
    ring
  have row (a : Two K) (i j : Bool) :
      rowCrossAt (fun p q => k*t p q) a i j = k*rowCrossAt t a i j := by
    unfold rowCrossAt
    ring
  constructor
  · intro i j
    apply mul_left_cancel₀ live
    calc
      k*colCrossAt t c i j = colCrossAt (fun p q => k*t p q) c i j := (col c i j).symm
      _ = y*colCrossAt (fun p q => k*t p q) m i j := h.column i j
      _ = k*(y*colCrossAt t m i j) := by rw [col]; ring
  · intro i j
    apply mul_left_cancel₀ live
    calc
      k*rowCrossAt t c i j = rowCrossAt (fun p q => k*t p q) c i j := (row c i j).symm
      _ = x*rowCrossAt (fun p q => k*t p q) m i j := h.row i j
      _ = k*(x*rowCrossAt t m i j) := by rw [row]; ring

end RKResearch.Certified.GradedPathHeight.MiddlePencil
