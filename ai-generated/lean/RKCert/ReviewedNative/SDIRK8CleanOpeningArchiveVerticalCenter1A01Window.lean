module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1A01UnitRead
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Polynomial.Div

@[expose] public section

/-! Exact small prefix operations on the existing scaled six
coordinates. Each multiplication asks only for the necessary
antidiagonal, so a narrow row read never evaluates higher slots. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open Polynomial
open VerticalCenter1Model (centerOneCubic)

abbrev A01Window := ℕ→A01Scaled

def a01WindowAdd (p q : A01Window) : A01Window :=
  fun i=>a01ZeroNormalized (a01ScaledAdd (p i) (q i))

def a01WindowSub (p q : A01Window) : A01Window :=
  fun i=>a01ZeroNormalized (a01ScaledSub (p i) (q i))

def a01WindowSum (f : ℕ→A01Scaled) : ℕ→A01Scaled
  | 0=>a01ScaledCast 0
  | n+1=>a01ZeroNormalized (a01ScaledAdd (a01WindowSum f n) (f n))

def a01WindowMul (p q : A01Window) : A01Window :=
  fun i=>a01WindowSum (fun j=>a01ZeroNormalized (a01ScaledMul (p j) (q (i-j)))) (i+1)

def a01WindowC (p : A01Scaled) : A01Window := fun i=>if i=0 then p else a01ScaledCast 0

def a01WindowX : A01Window := fun i=>if i=1 then a01ScaledCast 1 else a01ScaledCast 0

def a01WindowDivTwo (p : A01Window) : A01Window := fun i=>p (i+2)

variable {R : Type*} [CommRing R]

def A01WindowFits (a u w : R) (n : ℕ) (p : A01Window) (P : R[X]) : Prop :=
  ∀ i<n,a01UnitRead a u w (p i)=P.coeff i

theorem a01_window_narrow (a u w : R) {m n : ℕ} {p : A01Window} {P : R[X]}
    (small : m≤n) (fit : A01WindowFits a u w n p P) : A01WindowFits a u w m p P := by
  intro i hi
  exact fit i (lt_of_lt_of_le hi small)

theorem a01_window_const_fits (a u w : R) (n : ℕ) (p : A01Scaled) :
    A01WindowFits a u w n (a01WindowC p) (C (a01UnitRead a u w p)) := by
  intro i hi
  by_cases h : i=0
  · subst i
    simp only [a01WindowC,if_true,coeff_C_zero]
  · simp [a01WindowC,coeff_C,h,a01_unit_read_cast]

theorem a01_window_X_fits (a u w : R) (n : ℕ) :
    A01WindowFits a u w n a01WindowX (X:R[X]) := by
  intro i hi
  by_cases h : i=1
  · subst i
    simp only [a01WindowX,if_true,coeff_X_one,a01_unit_read_cast,Int.cast_one]
  · simp [a01WindowX,coeff_X,h,Ne.symm h,a01_unit_read_cast]

theorem a01_window_add_fits (a u w : R) (inverse : w*(1470:R)=1)
    (clean : u^2=1+2*u) (cubic : centerOneCubic u a=0) {n : ℕ}
    {p q : A01Window} {P Q : R[X]}
    (hp : A01WindowFits a u w n p P) (hq : A01WindowFits a u w n q Q) :
    A01WindowFits a u w n (a01WindowAdd p q) (P+Q) := by
  intro i hi
  simp only [a01WindowAdd,a01_unit_read_normalized,a01_unit_read_add a u w inverse clean cubic,
    hp i hi,hq i hi,coeff_add]

theorem a01_window_sub_fits (a u w : R) (inverse : w*(1470:R)=1)
    (clean : u^2=1+2*u) (cubic : centerOneCubic u a=0) {n : ℕ}
    {p q : A01Window} {P Q : R[X]}
    (hp : A01WindowFits a u w n p P) (hq : A01WindowFits a u w n q Q) :
    A01WindowFits a u w n (a01WindowSub p q) (P-Q) := by
  intro i hi
  simp only [a01WindowSub,a01_unit_read_normalized,a01_unit_read_sub a u w inverse clean cubic,
    hp i hi,hq i hi,coeff_sub]

private theorem a01_window_sum_read (a u w : R) (inverse : w*(1470:R)=1)
    (clean : u^2=1+2*u) (cubic : centerOneCubic u a=0) (f : ℕ→A01Scaled) (n : ℕ) :
    a01UnitRead a u w (a01WindowSum f n)=∑ i∈Finset.range n,a01UnitRead a u w (f i) := by
  induction n with
  | zero => simp [a01WindowSum,a01_unit_read_cast]
  | succ n ih =>
    rw [a01WindowSum,a01_unit_read_normalized,a01_unit_read_add a u w inverse clean cubic,
      ih,Finset.sum_range_succ]

theorem a01_window_mul_fits (a u w : R) (inverse : w*(1470:R)=1)
    (clean : u^2=1+2*u) (cubic : centerOneCubic u a=0) {n : ℕ}
    {p q : A01Window} {P Q : R[X]}
    (hp : A01WindowFits a u w n p P) (hq : A01WindowFits a u w n q Q) :
    A01WindowFits a u w n (a01WindowMul p q) (P*Q) := by
  intro i hi
  rw [a01WindowMul,a01_window_sum_read a u w inverse clean cubic,coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j < i + 1 := Finset.mem_range.mp hj
  rw [a01_unit_read_normalized,a01_unit_read_mul a u w inverse clean cubic,
    hp j (by omega),hq (i-j) (by omega)]

theorem a01_window_div_two_fits (a u w : R) {n : ℕ} {p : A01Window} {P : R[X]}
    (fit : A01WindowFits a u w (n+2) p P) :
    A01WindowFits a u w n (a01WindowDivTwo p) P.divX.divX := by
  intro i hi
  simpa only [a01WindowDivTwo,coeff_divX] using fit (i+2) (by omega)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
