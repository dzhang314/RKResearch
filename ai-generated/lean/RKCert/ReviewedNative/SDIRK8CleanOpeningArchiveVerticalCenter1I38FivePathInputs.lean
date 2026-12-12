module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38FiveData
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ScaleUnit
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1A01Window
import Mathlib.Tactic.FinCases

@[expose] public section

/-! The literal polynomial witness uses only three stored higher
coefficients. The constant and first coefficient are paid by
construction, with the same d used in the rear variable. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open Polynomial
open VerticalCenter1Model (centerOneCubic)

def i38ScaleSquareModel : A01Scaled :=
  a01ScaledMul centerOneI38ScaleCandidate centerOneI38ScaleCandidate

def i38FirstDiagonalModel : A01Scaled :=
  a01ScaledMul (a01ScaledMul a01ScaledDiagonal a01ScaledDiagonal) i38ScaleSquareModel

def i38FiveGWindow : A01Window :=
  fun i=>if h₀ : i=0 then a01ScaledDiagonal else if h₁ : i=1 then i38FirstDiagonalModel
    else if h : i < 5 then centerOneI38FiveHigher ⟨i-2,by omega⟩ else a01ScaledCast 0

def i38FiveVWindow : A01Window :=
  a01WindowAdd (a01WindowC (a01ScaledCast 1))
    (a01WindowMul (a01WindowC i38ScaleSquareModel) a01WindowX)

def i38FivePathWindow : Fin 3→A01Window :=
  ![i38FiveGWindow,a01WindowC a01ScaledOpening,i38FiveVWindow]

variable {R : Type*} [CommRing R]

noncomputable def a01WindowPolynomial (a u w : R) (n : ℕ) (p : A01Window) : R[X] :=
  ∑ i∈Finset.range n,C (a01UnitRead a u w (p i))*X^i

private theorem a01_window_polynomial_fits (a u w : R) (n : ℕ) (p : A01Window) :
    A01WindowFits a u w n p (a01WindowPolynomial a u w n p) := by
  intro i hi
  unfold a01WindowPolynomial
  rw [← lcoeff_apply, map_sum]
  simp only [lcoeff_apply,coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    exact ite_eq_right (Ne.symm hji)
  · intro no
    exact (no (Finset.mem_range.mpr hi)).elim

noncomputable def centerOneI38FiveDiagonal (a u w : R) : R[X] :=
  a01WindowPolynomial a u w 5 i38FiveGWindow

noncomputable def i38FiveActualPath (a u w : R) : Fin 3→R[X] :=
  ![centerOneI38FiveDiagonal a u w,C u,C (1:R)+C ((centerOneI38ScaleRead a u w)^2)*X]

private theorem i38_scalar_square_read (a u w : R) (inverse : w*(1470:R)=1)
    (clean : u^2=1+2*u) (cubic : centerOneCubic u a=0) :
    a01UnitRead a u w i38ScaleSquareModel=(centerOneI38ScaleRead a u w)^2 := by
  change a01UnitRead a u w i38ScaleSquareModel=(a01UnitRead a u w centerOneI38ScaleCandidate)^2
  rw [i38ScaleSquareModel,a01_unit_read_mul a u w inverse clean cubic,pow_two]

private theorem i38_first_diagonal_read (a u w : R) (inverse : w*(1470:R)=1)
    (clean : u^2=1+2*u) (cubic : centerOneCubic u a=0) :
    a01UnitRead a u w i38FirstDiagonalModel=a^2*(centerOneI38ScaleRead a u w)^2 := by
  have a₀ := a01_unit_read_of_fits a u w inverse (a01_scaled_diagonal_fits a u)
  simp only [i38FirstDiagonalModel,a01_unit_read_mul a u w inverse clean cubic,
    a₀,i38_scalar_square_read a u w inverse clean cubic,pow_two]

theorem center_one_five_diagonal_constant (a u w : R) (inverse : w*(1470:R)=1) :
    (centerOneI38FiveDiagonal a u w).coeff 0=a := by
  have h:=(a01_window_polynomial_fits a u w 5 i38FiveGWindow) 0 (by decide)
  change a01UnitRead a u w a01ScaledDiagonal=(centerOneI38FiveDiagonal a u w).coeff 0 at h
  rw [a01_unit_read_of_fits a u w inverse (a01_scaled_diagonal_fits a u)] at h
  exact h.symm

theorem center_one_five_diagonal_first (a u w : R) (inverse : w*(1470:R)=1)
    (clean : u^2=1+2*u) (cubic : centerOneCubic u a=0) :
    (centerOneI38FiveDiagonal a u w).coeff 1=a^2*(centerOneI38ScaleRead a u w)^2 := by
  have h:=(a01_window_polynomial_fits a u w 5 i38FiveGWindow) 1 (by decide)
  change a01UnitRead a u w i38FirstDiagonalModel=(centerOneI38FiveDiagonal a u w).coeff 1 at h
  rw [i38_first_diagonal_read a u w inverse clean cubic] at h
  exact h.symm

theorem i38_five_path_window_fits (a u w : R) (inverse : w*(1470:R)=1)
    (clean : u^2=1+2*u) (cubic : centerOneCubic u a=0) (i : Fin 3) :
    A01WindowFits a u w 5 (i38FivePathWindow i) (i38FiveActualPath a u w i) := by
  fin_cases i
  · exact a01_window_polynomial_fits a u w 5 i38FiveGWindow
  · have h:=a01_window_const_fits a u w 5 a01ScaledOpening
    rw [a01_unit_read_of_fits a u w inverse (a01_scaled_opening_fits a u)] at h
    exact h
  · have d:=a01_window_const_fits a u w 5 i38ScaleSquareModel
    rw [i38_scalar_square_read a u w inverse clean cubic] at d
    have a₁:=a01_window_const_fits a u w 5 (a01ScaledCast 1)
    rw [a01_unit_read_cast,Int.cast_one] at a₁
    exact a01_window_add_fits a u w inverse clean cubic a₁
      (a01_window_mul_fits a u w inverse clean cubic d (a01_window_X_fits a u w 5))

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
