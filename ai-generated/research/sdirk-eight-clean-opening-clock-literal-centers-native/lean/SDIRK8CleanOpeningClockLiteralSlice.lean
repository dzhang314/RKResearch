module

public import RKCert.ReviewedNative.IntegerQuadraticAffineEnvelope
public import RKCert.ReviewedNative.SDIRK8ValuationClockP00
public import RKCert.ReviewedNative.SDIRK8ValuationClockP01
public import RKCert.ReviewedNative.SDIRK8ValuationClockP02
public import RKCert.ReviewedNative.SDIRK8ValuationClockP03
public import RKCert.ReviewedNative.SDIRK8ValuationClockP04
public import RKCert.ReviewedNative.SDIRK8ValuationClockP05
public import RKCert.ReviewedNative.SDIRK8ValuationClockP06
public import RKCert.ReviewedNative.SDIRK8ValuationClockP07
public import RKCert.ReviewedNative.SDIRK8ValuationClockP08
public import RKCert.ReviewedNative.SDIRK8ValuationClockP09
public import RKCert.ReviewedNative.SDIRK8ValuationClockP10
public import RKCert.ReviewedNative.SDIRK8ValuationClockP11
public import RKCert.ReviewedNative.SDIRK8ValuationClockP12
public import RKCert.ReviewedNative.SDIRK8ValuationClockP13
public import RKCert.ReviewedNative.SDIRK8ValuationClockP14
public import RKCert.ReviewedNative.SDIRK8ValuationClockP15
public import RKCert.ReviewedNative.SDIRK8ValuationClockP16
public import RKCert.ReviewedNative.SDIRK8ValuationClockP17
public import RKCert.ReviewedNative.SDIRK8ValuationClockP18

@[expose] public section

/-! Read the already published nineteen literal clock-tensor rows
without importing their entire physical proof ancestry. The coefficient
claim here is about the literal centered slice. The equality with the
original tableau polynomial belongs to a separate compatibility leaf. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.LightClock
open IntegerPolyRootReplay IntegerPolyRootReplay.QuadraticAffine
open RegularClock.SymmetricSource Polynomial

def literalCoefficients : List (List ZP) :=
  [q0,q1,q2,q3,q4,q5,q6,q7,q8,q9,q10,q11,q12,q13,q14,q15,q16,q17,q18]

def scaledRow (d : ℕ) (D : ℤ) (j : ℕ) : List ZP→ZP
  | []=>[]
  | p::q=>D^d*p.getD j 0::scaledRow (d-1) D j q

def scaledSlice (d : ℕ) (D : ℤ) (j : ℕ) : List (List ZP)→List ZP
  | []=>[]
  | p::q=>scaledRow d D j p::scaledSlice (d-1) D j q

def literalSlice (D : ℤ) (r : ℕ) : List ZP :=
  scaledSlice 18 D (42-r) literalCoefficients

def opening : Base := 1+Zsqrtd.sqrtd

noncomputable def centeredSlicePolynomial (u : Base) (c D : ℤ) (r : ℕ) : Base[X] :=
  slicePolynomial ((D:Base)*u+(c:Base)) 1 (u*(c:Base)) u (literalSlice D r)

def centeredBound (u : Base) (c D : ℤ) (r B : ℕ) (z : Base) : Bool :=
  boundCheck ((D:Base)*u+(c:Base)) 1 (u*(c:Base)) u (literalSlice D r) B z

def centeredRe (u : Base) (c D : ℤ) (r B j : ℕ) (z : Base) : Bool :=
  reCheck ((D:Base)*u+(c:Base)) 1 (u*(c:Base)) u (literalSlice D r) B j z

def centeredIm (u : Base) (c D : ℤ) (r B j : ℕ) (z : Base) : Bool :=
  imCheck ((D:Base)*u+(c:Base)) 1 (u*(c:Base)) u (literalSlice D r) B j z

/-- Literal centered polynomial coefficient prefix, with all
three numerical checks explicit. No original-frame, valuation,
or extension-field hypothesis is silently inserted. -/
theorem literal_slice_prefix (u : Base) (c D : ℤ) (r B j : ℕ) (z : Base)
    (small : centeredBound u c D r B z=true)
    (recheck : centeredRe u c D r B j z=true)
    (imcheck : centeredIm u c D r B j z=true) :
    ∀n<j+1,(centeredSlicePolynomial u c D r).coeff n=if n=j then z else 0 :=
  slice_prefix_of_checks ((D:Base)*u+(c:Base)) 1 (u*(c:Base)) u
    (literalSlice D r) B j z small recheck imcheck

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.LightClock
