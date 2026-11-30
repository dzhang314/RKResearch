module

public import SDIRKSevenAAFiniteContact
public import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Integral raw contact on the finite quadratic spacing algebra -/
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open scoped Matrix BigOperators

section Integral
variable {R S : Type*} [CommRing R] [CommRing S]

def aaDoubleH (u x : R) : R :=
  2*u^2*(u-1)-2*u*(u-2)*(2*u-1)*x+(u-2)*(u-1)^2*x^2

def aaRawLeg (j : Fin 2) (z x : R) : R :=
  if j=0 then 20*x^3-30*z*x^2+12*z^2*x-z^3
  else 70*x^4-140*z*x^3+90*z^2*x^2-20*z^3*x+z^4

def aaRawClock (u : R) (i : Fin 3) : R := 1+(i.val:R)*u

def aaRawDet (a b c : Fin 3 → R) : R :=
  a 0*(b 1*c 2-b 2*c 1)-a 1*(b 0*c 2-b 2*c 0)+a 2*(b 0*c 1-b 1*c 0)

def aaRawD (j : Fin 2) (z u v : R) : R :=
  aaRawDet (fun i => aaDoubleH u (aaRawClock u i)^2)
    (fun i => aaDoubleH u (aaRawClock u i)*aaDoubleH v (z-aaRawClock u i))
    (fun i => aaRawLeg j z (aaRawClock u i))

/-- The raw doubled Legendre contact, with only integer operations.
Keeping it unstripped avoids introducing new nonvanishing assumptions. -/
def aaRawProjection (z u v : R) : R :=
  aaRawD 0 z u v * aaRawD 1 z v u + aaRawD 1 z u v * aaRawD 0 z v u

@[simp]
theorem aaRawProjection_map (f : R →+* S) (z u v : R) :
    f (aaRawProjection z u v)=aaRawProjection (f z) (f u) (f v) := by
  simp [aaRawProjection,aaRawD,aaRawDet,aaDoubleH,aaRawLeg,aaRawClock,map_ofNat]

private def aaQuadMap (f : R →+* S) (a s : R) :
    QuadraticAlgebra R a s →+* QuadraticAlgebra S (f a) (f s) where
  toFun q := ⟨f q.re,f q.im⟩
  map_zero' := by ext <;> simp
  map_one' := by
    ext
    · change f 1=1
      exact map_one f
    · change f 0=0
      exact map_zero f
  map_mul' _ _ := by ext <;> simp
  map_add' _ _ := by ext <;> simp

private def aaQuadEval (a s u : R) (root : u*u=a+s*u) :
    QuadraticAlgebra R a s →+* R where
  toFun q := q.re+q.im*u
  map_zero' := by simp
  map_one' := by
    change 1+0*u=1
    simp
  map_mul' x y := by
    simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
    linear_combination -(x.im*y.im)*root
  map_add' _ _ := by
    simp only [QuadraticAlgebra.re_add,QuadraticAlgebra.im_add]
    ring

/-- The arithmetic value in the free two-coordinate algebra with
generator satisfying U²=a+sU. For an actual tableau a=-uv and
s=u+v; no chosen square root or separability is a premise. -/
def aaRawQuadratic (z a s : R) : QuadraticAlgebra R a s :=
  aaRawProjection ⟨z,0⟩ ⟨0,1⟩ ⟨s,-1⟩

def aaRawQuadraticNorm (z a s : R) : R :=
  let q := aaRawQuadratic z a s
  q.re^2+s*q.re*q.im-a*q.im^2

@[simp]
theorem aaRawQuadraticNorm_map (f : R →+* S) (z a s : R) :
    f (aaRawQuadraticNorm z a s)=aaRawQuadraticNorm (f z) (f a) (f s) := by
  let g := aaQuadMap f a s
  have e : g (aaRawQuadratic z a s)=aaRawQuadratic (f z) (f a) (f s) := by
    unfold aaRawQuadratic
    rw [aaRawProjection_map]
    simp [g,aaQuadMap]
  have er : f (aaRawQuadratic z a s).re=(aaRawQuadratic (f z) (f a) (f s)).re :=
    congrArg QuadraticAlgebra.re e
  have ei : f (aaRawQuadratic z a s).im=(aaRawQuadratic (f z) (f a) (f s)).im :=
    congrArg QuadraticAlgebra.im e
  simp only [aaRawQuadraticNorm,map_add,map_sub,map_mul,map_pow,er,ei]

end Integral

noncomputable section
variable {K : Type*} [Field K] [CharZero K]

private theorem aaDoubleH_eq (u x : K) : aaDoubleH u x=2*arithmeticH u x := by
  unfold aaDoubleH arithmeticH
  ring

theorem aaRawD_eq (j : Fin 2) (z u v : K) : aaRawD j z u v=certificateD j z u v := by
  rw [certificateD,det_threeColumns]
  simp only [aaRawD,aaDoubleH_eq] <;> rfl

theorem aaRawProjection_eq (z u v : K) : aaRawProjection z u v=aaProjectionD z u v := by
  simp only [aaRawProjection,aaProjectionD,aaRawD_eq]

/-- A true zero of the raw contact forces its quadratic norm to vanish
on the actual sum and product. This follows by evaluation at the actual
spacing, not by reducing an unknown field element to a finite field. -/
theorem aa_raw_norm_zero_of_contact {z u v : K} (h : aaProjectionD z u v=0) :
    aaRawQuadraticNorm z (-(u*v)) (u+v)=0 := by
  let a := -(u*v)
  let s := u+v
  let Q := QuadraticAlgebra K a s
  have root : u*u=a+s*u := by unfold a s; ring
  let f : Q →+* K := aaQuadEval a s u root
  let p : Q := aaRawQuadratic z a s
  have vanish : f p=0 := by
    unfold p aaRawQuadratic
    rw [aaRawProjection_map]
    change aaRawProjection (z+0*u) (0+1*u) (s+(-1)*u)=0
    rw [show z+0*u=z by ring,show 0+1*u=u by ring,
      show s+(-1)*u=v by unfold s; ring,aaRawProjection_eq,h]
  change p.re+p.im*u=0 at vanish
  change p.re^2+s*p.re*p.im-a*p.im^2=0
  have e : p.re^2+s*p.re*p.im-a*p.im^2=(p.re+p.im*u)*(p.re+p.im*v) := by
    unfold a s
    ring
  rw [e,vanish,zero_mul]

#print axioms aaRawProjection_eq
#print axioms aaRawQuadraticNorm_map
#print axioms aa_raw_norm_zero_of_contact

end
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
