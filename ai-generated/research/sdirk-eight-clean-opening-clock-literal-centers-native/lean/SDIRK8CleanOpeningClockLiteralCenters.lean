module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningClockLiteralZero001003
public import RKCert.ReviewedNative.SDIRK8CleanOpeningClockLiteralZero004006
public import RKCert.ReviewedNative.SDIRK8CleanOpeningClockLiteralZero007009
public import RKCert.ReviewedNative.SDIRK8CleanOpeningClockLiteralZero010012
public import RKCert.ReviewedNative.SDIRK8CleanOpeningClockLiteralOne000002
public import RKCert.ReviewedNative.SDIRK8CleanOpeningClockLiteralOne003003
public import RKCert.ReviewedNative.SDIRK8CleanOpeningClockLiteralHalf000002
public import RKCert.ReviewedNative.SDIRK8CleanOpeningClockLiteralHalf003003

@[expose] public section

/-! The complete three literal center blocks. Each finite prefix is
obtained from the previously checked signed-radix slices, and the outer
degree cap 42 is explicit. No original-tableau equality or valuation
claim is part of this collector. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.LightClock
open IntegerPolyRootReplay.QuadraticAffine Polynomial
open scoped BigOperators

noncomputable def literalCenterPolynomial (u : Base) (c D : ℤ) : (Base[X])[X] :=
  ∑r∈Finset.range 43,C (centeredSlicePolynomial u c D r)*X^r

theorem literal_center_coeff (u : Base) (c D : ℤ) (r : ℕ) (bound : r≤42) :
    (literalCenterPolynomial u c D).coeff r=centeredSlicePolynomial u c D r := by
  classical
  unfold literalCenterPolynomial
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  have live : r∈Finset.range 43 := Finset.mem_range.mpr (by omega)
  calc
    _=if r=r then centeredSlicePolynomial u c D r else 0 := by
      apply Finset.sum_eq_single_of_mem r live
      intro k _ hk
      exact ite_eq_right (Ne.symm hk)
    _=_ := ite_eq_left rfl

theorem literal_center_coeff_outside (u : Base) (c D : ℤ) (r : ℕ) (outside : 42<r) :
    (literalCenterPolynomial u c D).coeff r=0 := by
  classical
  unfold literalCenterPolynomial
  rw [finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro k hk
  rw [coeff_C_mul_X_pow]
  exact ite_eq_right (show r≠k by
    have small:=Finset.mem_range.mp hk
    omega)

/-- Ascending coefficient list of the degree-12 literal initial form. -/
def zeroBoundary : List Base :=
  [zero_slice_012_boundary,zero_slice_011_boundary,zero_slice_010_boundary,zero_slice_009_boundary,zero_slice_008_boundary,zero_slice_007_boundary,zero_slice_006_boundary,zero_slice_005_boundary,zero_slice_004_boundary,zero_slice_003_boundary,zero_slice_002_boundary,zero_slice_001_boundary,pilotBoundary]

theorem zero_prefix_all (r : ℕ) (bound : r≤12) :
    ∀j<12-r+1,(centeredSlicePolynomial opening 0 1 r).coeff j=
      if j=12-r then zeroBoundary.getD (12-r) 0 else 0 := by
  have cover : r=0∨r=1∨r=2∨r=3∨r=4∨r=5∨r=6∨r=7∨r=8∨r=9∨r=10∨r=11∨r=12 := by omega
  rcases cover with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact literal_slice_prefix opening 0 1 0 pilotRadix 12 pilotBoundary
      pilot_bound pilot_re pilot_im
  · exact zero_slice_001_prefix
  · exact zero_slice_002_prefix
  · exact zero_slice_003_prefix
  · exact zero_slice_004_prefix
  · exact zero_slice_005_prefix
  · exact zero_slice_006_prefix
  · exact zero_slice_007_prefix
  · exact zero_slice_008_prefix
  · exact zero_slice_009_prefix
  · exact zero_slice_010_prefix
  · exact zero_slice_011_prefix
  · exact zero_slice_012_prefix

theorem zero_literal_lower (i j : ℕ) (low : i+j<12) :
    ((literalCenterPolynomial opening 0 1).coeff i).coeff j=0 := by
  rw [literal_center_coeff opening 0 1 i (by omega)]
  have h:=zero_prefix_all i (by omega) j (by omega)
  rw [ite_eq_right (show j≠12-i by omega)] at h
  exact h

theorem zero_literal_boundary (j : ℕ) (bound : j≤12) :
    ((literalCenterPolynomial opening 0 1).coeff (12-j)).coeff j=zeroBoundary.getD j 0 := by
  rw [literal_center_coeff opening 0 1 (12-j) (by omega)]
  have h:=zero_prefix_all (12-j) (by omega) j (by omega)
  have index : 12-(12-j)=j := by omega
  rw [index,ite_eq_left (show j=j from rfl)] at h
  exact h

/-- Ascending coefficient list of the degree-3 literal initial form. -/
def oneBoundary : List Base :=
  [one_slice_003_boundary,one_slice_002_boundary,one_slice_001_boundary,one_slice_000_boundary]

theorem one_prefix_all (r : ℕ) (bound : r≤3) :
    ∀j<3-r+1,(centeredSlicePolynomial opening 1 1 r).coeff j=
      if j=3-r then oneBoundary.getD (3-r) 0 else 0 := by
  have cover : r=0∨r=1∨r=2∨r=3 := by omega
  rcases cover with rfl|rfl|rfl|rfl
  · exact one_slice_000_prefix
  · exact one_slice_001_prefix
  · exact one_slice_002_prefix
  · exact one_slice_003_prefix

theorem one_literal_lower (i j : ℕ) (low : i+j<3) :
    ((literalCenterPolynomial opening 1 1).coeff i).coeff j=0 := by
  rw [literal_center_coeff opening 1 1 i (by omega)]
  have h:=one_prefix_all i (by omega) j (by omega)
  rw [ite_eq_right (show j≠3-i by omega)] at h
  exact h

theorem one_literal_boundary (j : ℕ) (bound : j≤3) :
    ((literalCenterPolynomial opening 1 1).coeff (3-j)).coeff j=oneBoundary.getD j 0 := by
  rw [literal_center_coeff opening 1 1 (3-j) (by omega)]
  have h:=one_prefix_all (3-j) (by omega) j (by omega)
  have index : 3-(3-j)=j := by omega
  rw [index,ite_eq_left (show j=j from rfl)] at h
  exact h

/-- Ascending coefficient list of the degree-3 literal initial form. -/
def halfBoundary : List Base :=
  [half_slice_003_boundary,half_slice_002_boundary,half_slice_001_boundary,half_slice_000_boundary]

theorem half_prefix_all (r : ℕ) (bound : r≤3) :
    ∀j<3-r+1,(centeredSlicePolynomial opening 1 2 r).coeff j=
      if j=3-r then halfBoundary.getD (3-r) 0 else 0 := by
  have cover : r=0∨r=1∨r=2∨r=3 := by omega
  rcases cover with rfl|rfl|rfl|rfl
  · exact half_slice_000_prefix
  · exact half_slice_001_prefix
  · exact half_slice_002_prefix
  · exact half_slice_003_prefix

theorem half_literal_lower (i j : ℕ) (low : i+j<3) :
    ((literalCenterPolynomial opening 1 2).coeff i).coeff j=0 := by
  rw [literal_center_coeff opening 1 2 i (by omega)]
  have h:=half_prefix_all i (by omega) j (by omega)
  rw [ite_eq_right (show j≠3-i by omega)] at h
  exact h

theorem half_literal_boundary (j : ℕ) (bound : j≤3) :
    ((literalCenterPolynomial opening 1 2).coeff (3-j)).coeff j=halfBoundary.getD j 0 := by
  rw [literal_center_coeff opening 1 2 (3-j) (by omega)]
  have h:=half_prefix_all (3-j) (by omega) j (by omega)
  have index : 3-(3-j)=j := by omega
  rw [index,ite_eq_left (show j=j from rfl)] at h
  exact h

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.LightClock
