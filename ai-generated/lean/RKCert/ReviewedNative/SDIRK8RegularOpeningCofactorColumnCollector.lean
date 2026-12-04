module

public import RKCert.ReviewedNative.SDIRK8RegularOpeningCofactorSparseGate00
public import RKCert.ReviewedNative.SDIRK8RegularOpeningCofactorSparseGate01
public import RKCert.ReviewedNative.SDIRK8RegularOpeningCofactorSparseGate02
public import RKCert.ReviewedNative.SDIRK8RegularOpeningCofactorSparseGate03
public import RKCert.ReviewedNative.SDIRK8RegularOpeningCofactorSparseGate04
public import RKCert.ReviewedNative.SDIRK8RegularOpeningCofactorSparseGate05
public import RKCert.ReviewedNative.SDIRK8RegularOpeningCofactorSparseGate06
public import RKCert.ReviewedNative.SDIRK8RegularOpeningCofactorSparseGate07
public import RKCert.ReviewedNative.SDIRK8RegularOpeningCofactorSparseGate08
public import RKCert.ReviewedNative.SDIRK8RegularOpeningCofactorSparseGate09
public import RKCert.ReviewedNative.SDIRK8RegularOpeningCofactorSparseGate10
public import RKCert.ReviewedNative.SDIRK8RegularOpeningCofactorSparseGate11
public import RKCert.ReviewedNative.SDIRK8RegularOpeningCofactorSparseGate12
public import RKCert.ReviewedNative.SDIRK8RegularOpeningCofactorSparseGate13
public import RKCert.ReviewedNative.SDIRK8RegularOpeningCofactorSparseGate14
public import RKCert.ReviewedNative.SDIRK8RegularOpeningCofactorSparseGate15
public import RKCert.ReviewedNative.SDIRK8RegularOpeningCofactorSparseGate16
public import RKCert.ReviewedNative.SDIRK8RegularOpeningCofactorSparseGate17
public import RKCert.ReviewedNative.SDIRK8RegularOpeningCofactorSparseGate18
public import RKCert.ReviewedNative.SDIRK8RegularOpeningCofactorSparseGate19
public import RKCert.ReviewedNative.SDIRK8RegularOpeningCofactorSparseGate20
public import RKCert.ReviewedNative.SDIRK8RegularOpeningCofactorSparseGate21
public import RKCert.ReviewedNative.SDIRK8RegularOpeningCofactorSparseGate22
public import RKCert.ReviewedNative.SDIRK8RegularOpeningCofactorSparseGate23
public import RKCert.ReviewedNative.SDIRK8RegularOpeningCofactorSparseGate24
public import RKCert.ReviewedNative.SDIRK8RegularOpeningCofactorSparseGate25
public import RKCert.ReviewedNative.SDIRK8RegularOpeningCofactorSparseGate26
public import RKCert.ReviewedNative.SDIRK8RegularOpeningCofactorSparseGate27
public import RKCert.ReviewedNative.SDIRK8RegularOpeningCofactorSparseGate28
public import RKCert.ReviewedNative.SDIRK8RegularOpeningCofactorSparseGate29
public import RKCert.ReviewedNative.SDIRK8RegularOpeningCofactorSparseGate30
public import RKCert.ReviewedNative.SDIRK8RegularOpeningCofactorSparseGate31
public import RKCert.ReviewedNative.SDIRK8RegularOpeningCofactorSparseGate32
import Mathlib.Tactic.FinCases

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening

open IntegerPolyRootReplay NativePencilProjection

theorem regular_all_columns (n : Fin 33) : regularColumnCheck n.val=true := by
  rw [←regular_sparse_same]
  fin_cases n
  · exact regular_sparse_00
  · exact regular_sparse_01
  · exact regular_sparse_02
  · exact regular_sparse_03
  · exact regular_sparse_04
  · exact regular_sparse_05
  · exact regular_sparse_06
  · exact regular_sparse_07
  · exact regular_sparse_08
  · exact regular_sparse_09
  · exact regular_sparse_10
  · exact regular_sparse_11
  · exact regular_sparse_12
  · exact regular_sparse_13
  · exact regular_sparse_14
  · exact regular_sparse_15
  · exact regular_sparse_16
  · exact regular_sparse_17
  · exact regular_sparse_18
  · exact regular_sparse_19
  · exact regular_sparse_20
  · exact regular_sparse_21
  · exact regular_sparse_22
  · exact regular_sparse_23
  · exact regular_sparse_24
  · exact regular_sparse_25
  · exact regular_sparse_26
  · exact regular_sparse_27
  · exact regular_sparse_28
  · exact regular_sparse_29
  · exact regular_sparse_30
  · exact regular_sparse_31
  · exact regular_sparse_32

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening
