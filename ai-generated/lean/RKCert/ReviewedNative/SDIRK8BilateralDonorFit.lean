module

public import RKCert.ReviewedNative.SDIRK8DonorFitD7F
public import RKCert.ReviewedNative.SDIRK8DonorFitD7R
public import RKCert.ReviewedNative.SDIRK8DonorFitD28F
public import RKCert.ReviewedNative.SDIRK8DonorFitD28R

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart
open QuadraticPackedRead TwoSiteSquare

/-- Explicit two-coordinate rational functions in the diagonal and the
actual first middle singleton clock. The second coordinate is unnecessary
on the twenty-eighth factor. Neither endpoint defines an auxiliary root. -/
def survivor : Case→Bool→Form
  | .seven,false=>D7F.v_root
  | .seven,true=>D7R.v_root
  | .twentyEight,false=>D28F.v_root
  | .twentyEight,true=>D28R.v_root

variable {K : Type*} [Field K] [CharZero K]

theorem both_fits (c : Case) (r : Bool) (g z : K) (p : Point c g z) :
    let I:=chart c r g z
    Fit (pencil I.T I.g I.h I.j) (val (survivor c r) g z) := by
  cases c <;> cases r
  · exact D7F.fit _ _ p
  · exact D7R.fit _ _ p
  · exact D28F.fit _ _ p
  · exact D28R.fit _ _ p

theorem actual_options (c : Case) (r : Bool) (g z x y B : K) (p : Point c g z)
    (xv : val (X c) g z=x) (yv : val (Y c) g z=y)
    (gate0 : let I:=actual r g x y;gate I.T I.g B I.h I.j=0) :
    B=0 ∨ B=val (survivor c r) g z := by
  apply root_options (both_fits c r g z p)
  simpa only [chart,xv,yv] using gate0

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart
