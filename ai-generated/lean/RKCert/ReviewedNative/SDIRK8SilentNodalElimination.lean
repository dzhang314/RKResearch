module

public import RKCert.ReviewedNative.GradedAffineNodalMoments
public import RKCert.ReviewedNative.SDIRK8FifthTapElimination
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! On a forward vertical end the last seven original nodes have denominator-
cleared linear presentations. Their nodal integral is quadratic in the one
unknown fourth abscissa. Eliminate it against the physical strict pencil. -/
namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.Silent
open GradedPathHeight.MiddlePencil IntegerPolyRootReplay IntegerPolyRootReplay.Packing Bivariate GridCircuit
variable {K : Type*} [Field K]

def first (d : CellData) (g v a : K) (k : Kind) : K :=
  modelTable d g v 0 .hop false false*modelTable d g v a k true false-
  modelTable d g v a .hop true false*modelTable d g v 0 k false false

def column (d : CellData) (g v : K) (k : Kind) : K :=
  colCross (modelTable d g v 0 .hop) (modelTable d g v 0 k)

def tail (d : CellData) (g v q : K) : List (K×K) :=
  [(q,1),(column d g v .clock,column d g v .mass),(1-g*(1+2*v),1),(1-g*(1+v),1),(1-g,1)]

def factors (d : CellData) (g v q a : K) : List (K×K) :=
  (first d g v a .clock,first d g v a .mass)::(1-a,1)::tail d g v q

theorem first_affine (d : CellData) (g v a : K) (k : Kind) :
    first d g v a k=first d g v 0 k+a*(first d g v 1 k-first d g v 0 k):=by
  simp only [first,modelTable]
  ring

/-- Coefficients in the regular fourth abscissa of the cleared seven-factor integral. -/
def coeff (r : ℕ) (d₀ d₁ c₀ c₁ t₁ t₂ t₃ : K) : K :=
  match r with
  | 0 => d₀*(t₃-t₂)-c₀*(t₂-t₁)
  | 1 => d₁*(t₃-t₂)+d₀*t₂-c₁*(t₂-t₁)-c₀*t₁
  | _ => d₁*t₂-c₁*t₁

def coeffAt (d : CellData) (g v q : K) (r : ℕ) : K :=
  let D:=first d g v 0 .mass
  let C:=first d g v 0 .clock
  let t:=AffineNodal.cleared (tail d g v q)
  coeff r D (first d g v 1 .mass-D) C (first d g v 1 .clock-C) (t 1) (t 2) (t 3)

theorem actual_quadratic (d : CellData) (g v q a : K) :
    AffineNodal.cleared (factors d g v q a) 1=
    coeffAt d g v q 0+a*coeffAt d g v q 1+a^2*coeffAt d g v q 2:=by
  rw [factors,AffineNodal.cleared,AffineNodal.cleared,AffineNodal.cleared,
    first_affine d g v a .mass,first_affine d g v a .clock]
  simp only [coeffAt,coeff]
  ring

def eliminated (d : CellData) (g v q : K) : K :=
  let s:=modelDet d .hop g v 0
  let l:=modelDet d .hop g v 1-s
  l^2*coeffAt d g v q 0-s*l*coeffAt d g v q 1+s^2*coeffAt d g v q 2

theorem nonzero_at_fourth (d : CellData) (g v q a : K) (fourth : FourthAbscissa d g v a)
    (nz : eliminated d g v q≠0) : AffineNodal.cleared (factors d g v q a) 1≠0:=by
  let s:=modelDet d .hop g v 0
  let l:=modelDet d .hop g v 1-s
  change l≠0 ∧ a= -s/l at fourth
  have e:=(eq_div_iff fourth.1).mp fourth.2
  intro dead
  apply nz
  rw [actual_quadratic] at dead
  change l^2*coeffAt d g v q 0-s*l*coeffAt d g v q 1+s^2*coeffAt d g v q 2=0
  linear_combination l^2*dead-
    (l*coeffAt d g v q 1+(a*l-s)*coeffAt d g v q 2)*e

end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.Silent
