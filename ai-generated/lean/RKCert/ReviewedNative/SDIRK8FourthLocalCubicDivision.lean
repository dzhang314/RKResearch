module

public import RKCert.ReviewedNative.SDIRK8FourthLocalCubicExpressions

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic
open Polynomial Primitive DelayedRatio Opening Interpolation MidpointFour
variable {K : Type*} [Field K]

def donorShift (v : K) (i : Fin 3) := (i.val:K)*v

theorem interp_node (g t : K) (a : Fin 3→K) (i : Fin 3) :
    polynomial (quadratic false g t a) (point false g t i)=2*t^2*a i := by
  fin_cases i <;> norm_num [polynomial,quadratic,point,side] <;> ring

theorem num_at_node {v : K} (k : feed v≠0) (i : Fin 3) :
    num v (donorShift v i)=localDefect v i*den v (donorShift v i) := by
  fin_cases i
  · change num v (((0:ℕ):K)*v)=1*den v (((0:ℕ):K)*v)
    rw [Nat.cast_zero,zero_mul];unfold num den;ring
  · change num v (((1:ℕ):K)*v)=beta v*den v (((1:ℕ):K)*v)
    rw [Nat.cast_one,one_mul];unfold num den beta Primitive.B;ring
  · change num v (2*v)=(thirdNumerator v/feed v)*den v (2*v)
    field_simp [k]
    simp only [num,den,thirdNumerator,feed,beta,cubic,Primitive.B]
    ring

theorem samples (g v : K) (k : feed v≠0) (i : Fin 3) :
    let x:=g*(1+donorShift v i)
    mass g v*gauss x=localDefect v i*polynomial (coefP false g v) x ∧
    polynomial (coefD false g v) x=mass g v*localDefect v i := by
  have h : g*(1+donorShift v i)=point false g (g*v) i:=by
    change g*(1+(i.val:K)*v)=g+(i.val:K)*(g*v);ring
  dsimp only
  rw [h,coefP,coefD,interp_node,interp_node]
  obtain ⟨scale,data⟩:=scaledSamples k i
  unfold mass Interpolation.samples
  constructor
  · linear_combination -(2*(g*v)^2*gauss (point false g (g*v) i))*scale
  · rw [data];ring

theorem raw_at_node (g v : K) (k : feed v≠0) (i : Fin 3) :
    (raw₀ g v).eval (donorShift v i)=0 ∧ (raw₁ g v).eval (donorShift v i)=0 := by
  have id:=num_at_node k i
  have law:=samples g v k i
  let H:=donorShift v i
  change mass g v*gauss (g*(1+H))=localDefect v i*polynomial (coefP false g v) (g*(1+H)) ∧
    polynomial (coefD false g v) (g*(1+H))=mass g v*localDefect v i at law
  change num v H=localDefect v i*den v H at id
  change (raw₀ g v).eval H=0 ∧ (raw₁ g v).eval H=0
  rw [eval_raw₀,eval_raw₁,id]
  constructor
  · linear_combination (den v H)^2*law.1
  · rw [law.2];ring

theorem divisions [CharZero K] (g v : K) (nv : v≠0) (k : feed v≠0) :
    PolynomialSimpleQuotient.three (0:K) v (2*v)*k₀ g v=raw₀ g v ∧
    PolynomialSimpleQuotient.three (0:K) v (2*v)*k₁ g v=raw₁ g v := by
  have zero:=raw_at_node g v k 0
  have one:=raw_at_node g v k 1
  have two:=raw_at_node g v k 2
  change (raw₀ g v).eval (((0:ℕ):K)*v)=0 ∧ (raw₁ g v).eval (((0:ℕ):K)*v)=0 at zero
  change (raw₀ g v).eval (((1:ℕ):K)*v)=0 ∧ (raw₁ g v).eval (((1:ℕ):K)*v)=0 at one
  change (raw₀ g v).eval (2*v)=0 ∧ (raw₁ g v).eval (2*v)=0 at two
  rw [Nat.cast_zero,zero_mul] at zero
  rw [Nat.cast_one,one_mul] at one
  have bc : v≠2*v:=by intro eq;apply nv;linear_combination -eq
  have ac : (0:K)≠2*v:=(mul_ne_zero (by norm_num) nv).symm
  exact ⟨PolynomialSimpleQuotient.three_times_strip _ nv.symm ac bc zero.1 one.1 two.1,
    PolynomialSimpleQuotient.three_times_strip _ nv.symm ac bc zero.2 one.2 two.2⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic
