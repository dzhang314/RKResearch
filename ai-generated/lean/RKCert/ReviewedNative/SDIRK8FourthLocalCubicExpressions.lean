module

public import RKCert.ReviewedNative.SDIRK8FourthPrimitiveCollision
public import RKCert.ReviewedNative.PolynomialThreeNodeExactQuotient

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic
open Polynomial Primitive DelayedRatio Opening Interpolation MidpointFour
variable {K : Type*} [Field K]

/-- The polynomial indeterminate is the dimensionless *shift* H (the local clock
in the traditional fourth-row equation is 1+H). -/
noncomputable def clock (g : K) : K[X] := C g*(1+X)
noncomputable def n (v : K) : K[X] := num (C v) X
noncomputable def d (v : K) : K[X] := den (C v) X
noncomputable def quartic (g : K) : K[X] :=
  let x:=clock g
  1-20*x+90*x^2-140*x^3+70*x^4
noncomputable def poly (g : K) (a : Fin 3→K) : K[X] :=
  C (a 0)+C (a 1)*clock g+C (a 2)*(clock g)^2

noncomputable def raw₀ (g v : K) : K[X] :=
  PolynomialSimpleQuotient.quadratic 0 (-poly g (coefP false g v)) (C (mass g v)*quartic g) (n v) (d v)
noncomputable def raw₁ (g v : K) : K[X] :=
  PolynomialSimpleQuotient.quadratic (-C (mass g v)) (poly g (coefD false g v)) 0 (n v) (d v)

noncomputable def k₀ (g v : K) : K[X] := PolynomialSimpleQuotient.strip 0 v (2*v) (raw₀ g v)
noncomputable def k₁ (g v : K) : K[X] := PolynomialSimpleQuotient.strip 0 v (2*v) (raw₁ g v)

theorem eval_n (v h : K) : (n v).eval h=num v h := by
  simp only [n,num,Primitive.B,eval_mul,eval_add,eval_sub,eval_pow,eval_one,eval_ofNat,eval_X,eval_C]

theorem eval_d (v h : K) : (d v).eval h=den v h := by
  simp only [d,den,Primitive.B,eval_mul,eval_add,eval_sub,eval_pow,eval_one,eval_ofNat,eval_X,eval_C]

theorem eval_quartic (g h : K) : (quartic g).eval h=gauss (g*(1+h)) := by
  simp only [quartic,clock,gauss,eval_mul,eval_add,eval_sub,eval_pow,eval_one,eval_ofNat,eval_X,eval_C]

theorem eval_poly (g h : K) (a : Fin 3→K) : (poly g a).eval h=polynomial a (g*(1+h)) := by
  simp only [poly,clock,polynomial,eval_mul,eval_add,eval_pow,eval_one,eval_X,eval_C]

theorem eval_raw₀ (g v h : K) :
    (raw₀ g v).eval h=mass g v*gauss (g*(1+h))*(den v h)^2-
      polynomial (coefP false g v) (g*(1+h))*num v h*den v h := by
  simp only [raw₀,PolynomialSimpleQuotient.quadratic,eval_zero,eval_neg,eval_add,eval_mul,eval_C,
    eval_n,eval_d,eval_quartic,eval_poly]
  ring

theorem eval_raw₁ (g v h : K) :
    (raw₁ g v).eval h=num v h*(polynomial (coefD false g v) (g*(1+h))*den v h-mass g v*num v h) := by
  simp only [raw₁,PolynomialSimpleQuotient.quadratic,eval_zero,eval_neg,eval_add,eval_mul,eval_C,
    eval_n,eval_d,eval_poly]
  ring

/-- Written in its own clock coordinate, the reflected numerator is literally
the same local expression, not an approximation to a transformed tableau. -/
theorem own_quadratic (rev : Bool) (g t x : K) (a : Fin 3→K) :
    polynomial (quadratic rev g t a) (side rev x)=polynomial (quadratic false g t a) x := by
  cases rev
  · rfl
  · simp [polynomial,quadratic,side];ring

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic
