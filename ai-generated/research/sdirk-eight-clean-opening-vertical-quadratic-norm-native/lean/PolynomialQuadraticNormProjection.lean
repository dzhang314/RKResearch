module

public import RKCert.ReviewedNative.PolynomialBivariateProjection
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Restrict an integer bivariate Horner word to the quadratic
opening equation `v²=2v+1`. The norm is a univariate integer
circuit. Neither the second coordinate nor the diagonal is divided. -/
namespace RKResearch.Certified.IntegerPolyRootReplay.Packing.Bivariate.QuadraticNorm

def pair : Outer → Expr × Expr
  | [] => (.atom [],.atom [])
  | a::t =>
    let q := pair t
    (.plus a q.2,.plus q.1 (.coeff 2 q.2))

def normExpr (p : Outer) : Expr :=
  let q := pair p
  .minus (.plus (.times q.1 q.1) (.coeff 2 (.times q.1 q.2))) (.times q.2 q.2)

variable {K : Type*} [CommRing K]

theorem pair_read (g v : K) (clean : 1+2*v-v^2=0) (p : Outer) :
    value g v p=read g (pair p).1+v*read g (pair p).2 := by
  induction p with
  | nil =>
    change 0=0+v*0
    simp
  | cons a t ih =>
    simp only [value,pair,read,ih,Int.cast_ofNat]
    linear_combination -(read g (pair t).2)*clean

/-- A zero on either quadratic opening gives a zero of the
univariate norm. This statement does not require a square-root choice. -/
theorem norm_read_zero (g v : K) (clean : 1+2*v-v^2=0)
    (p : Outer) (root : value g v p=0) : read g (normExpr p)=0 := by
  let a := read g (pair p).1
  let b := read g (pair p).2
  have e : a+v*b=0 := (pair_read g v clean p).symm.trans root
  change a*a+((2:ℤ):K)*(a*b)-b*b=0
  rw [Int.cast_ofNat]
  calc
    _=(a+v*b)*(a+(2-v)*b) := by linear_combination -(b*b)*clean
    _=0 := by rw [e,zero_mul]

end RKResearch.Certified.IntegerPolyRootReplay.Packing.Bivariate.QuadraticNorm
