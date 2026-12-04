module

public import RKCert.ReviewedNative.SDIRK8RegularOpeningCofactorDeflation
public import RKCert.ReviewedNative.SDIRK8RegularOpeningCofactorColumnCollector

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening

open Polynomial IntegerPolyRootReplay NativePencilProjection
open RegularClock.FrontClock.Split337

theorem regular_raw_axis_root {K : Type*} [Field K] (g u : K)
    (e : tensorRead g u evenData=0) (h : regularValue g u=0) :
    IntegerPolyRootReplay.eval regularRawR u=0 := by
  have q := sum_product_identity_of_column_checks regularCofactorA regularCofactorB
    evenColumns discriminantColumns regularRawR (2^576) 32 (by decide) (by decide)
    regular_all_columns
  let φ := tEval u g
  have read := congrArg φ q
  have out : φ (C (IntegerPolyRootReplay.eval regularRawR (X : ZPoly)))=
      IntegerPolyRootReplay.eval regularRawR u := by
    change (C (IntegerPolyRootReplay.eval regularRawR (X : ZPoly))).eval₂ (zEval u) g=_
    have hx : zEval u (X : ZPoly)=u := eval₂_X _ _
    rw [eval₂_C,Kronecker.map_horner,hx]
  have e' : φ (tensorPolynomial evenColumns)=0 :=
    (tensorPolynomial_read u g evenColumns).trans ((evenColumns_read g u).trans e)
  have h' : φ (tensorPolynomial discriminantColumns)=0 :=
    (tensorPolynomial_read u g discriminantColumns).trans ((discriminantColumns_read g u).trans h)
  rw [out] at read
  simpa only [map_add,map_mul,e',h',mul_zero,add_zero] using read.symm

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening
