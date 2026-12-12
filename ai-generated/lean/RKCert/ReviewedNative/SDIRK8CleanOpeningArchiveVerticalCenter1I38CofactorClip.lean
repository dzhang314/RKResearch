module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38FivePathInputs
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38FivePathInputs
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Construct, rather than divide by, the short polynomial
representative for a fitted window. R0/R1 use width five; the
two other exact cofactors use width three and are zero-padded. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open Polynomial

variable {R : Type*} [CommRing R]

def i38WindowPad (n : ℕ) (r : A01Window) : A01Window :=
  fun j=>if j<n then r j else a01ScaledCast 0

theorem i38_window_pad_fits (a u w : R) (p : A01Window) (n m : ℕ) :
    A01WindowFits a u w m (i38WindowPad n p) (a01WindowPolynomial a u w n p) := by
  intro j _
  by_cases small : j < n
  · simp only [i38WindowPad,small,if_true]
    exact a01_window_polynomial_fits a u w n p j small
  · have z : (a01WindowPolynomial a u w n p).coeff j=0 := by
      unfold a01WindowPolynomial
      rw [←lcoeff_apply,map_sum]
      apply Finset.sum_eq_zero
      intro k hk
      have ne : j≠k := fun e=>small (e.symm ▸ Finset.mem_range.mp hk)
      simp only [lcoeff_apply,coeff_C_mul_X_pow,if_neg ne]
    simp only [i38WindowPad,small,if_false,a01_unit_read_cast,Int.cast_zero,z]

theorem i38_window_polynomial_tail (a u w : R) (p : A01Window) (P : R[X]) (n : ℕ)
    (fit : A01WindowFits a u w n p P) :
    (X:R[X])^n∣P-a01WindowPolynomial a u w n p := by
  apply X_pow_dvd_iff.mpr
  intro j hj
  rw [coeff_sub,←fit j hj,←a01_window_polynomial_fits a u w n p j hj,sub_self]

def i38CofactorWidth (i : Fin 4) : ℕ :=
  if i.val < 2 then 5 else 3

def i38CofactorClipWindows (r : Fin 4→A01Window) (i : Fin 4) : A01Window :=
  if i.val < 2 then r i else i38WindowPad 3 (r i)

noncomputable def i38CofactorClipPolys (a u w : R) (T : Fin 4→R[X])
    (r : Fin 4→A01Window) (i : Fin 4) : R[X] :=
  if i.val < 2 then T i else a01WindowPolynomial a u w 3 (r i)

theorem i38_cofactor_clip_fits (a u w : R) (T : Fin 4→R[X]) (r : Fin 4→A01Window)
    (fit : ∀i,A01WindowFits a u w (i38CofactorWidth i) (r i) (T i)) (i : Fin 4) :
    A01WindowFits a u w 5 (i38CofactorClipWindows r i) (i38CofactorClipPolys a u w T r i) := by
  fin_cases i
  · exact fit 0
  · exact fit 1
  · exact i38_window_pad_fits a u w (r 2) 3 5
  · exact i38_window_pad_fits a u w (r 3) 3 5

theorem i38_cofactor_clip_tail (a u w : R) (T : Fin 4→R[X]) (r : Fin 4→A01Window)
    (fit : ∀i,A01WindowFits a u w (i38CofactorWidth i) (r i) (T i)) (i : Fin 4)
    (large : (2 : ℕ) ≤ i.val) :
    (X:R[X])^3∣T i-i38CofactorClipPolys a u w T r i := by
  have h : ¬i.val < 2 := not_lt_of_ge large
  have f:=fit i
  simp only [i38CofactorWidth,h,if_false] at f
  simp only [i38CofactorClipPolys,h,if_false]
  exact i38_window_polynomial_tail a u w (r i) (T i) 3 f

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
