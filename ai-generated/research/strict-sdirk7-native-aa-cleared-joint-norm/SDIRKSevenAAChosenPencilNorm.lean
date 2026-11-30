module
public import SDIRKSevenAAClearedPencil
public import FiniteFreeResidueLift
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch.FiniteFreeResidueLift

section Exact
variable {R T : Type*} [CommRing R] [CommRing T]

/-- The first three literal coefficient rows: column pair 0/1,
and degree pairs 0/1, 0/2, and 1/2. -/
def aaChosenPencil (z u v : R) : R := pencilMinor (aaPolyMinorCoeffs z u v) (fun i=>(0,i))

theorem aaChosenPencil_map (f : R→+*T) (z u v : R) :
    f (aaChosenPencil z u v)=aaChosenPencil (f z) (f u) (f v) := by
  simp only [aaChosenPencil,pencilMinor,map_add,map_sub,map_mul,aaPolyMinorCoeffs_map]

def aaPencilQuadMap (f : R→+*T) (a s : R) :
    QuadraticAlgebra R a s →+* QuadraticAlgebra T (f a) (f s) where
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

private def aaPencilQuadEval (a s u : R) (root : u*u=a+s*u) :
    QuadraticAlgebra R a s →+* R where
  toFun q := q.re+q.im*u
  map_zero' := by simp
  map_one' := by
    change 1+0*u=1
    simp
  map_mul' x y := by
    simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
    linear_combination -(x.im*y.im)*root
  map_add' x y := by
    simp only [QuadraticAlgebra.re_add,QuadraticAlgebra.im_add]
    ring

def aaPencilQuadratic (z a s : R) : QuadraticAlgebra R a s :=
  aaChosenPencil ⟨z,0⟩ ⟨0,1⟩ ⟨s,-1⟩

/-- One denominator-free joint polynomial replacing all pencil rows in
the residue test. The U/V quadratic algebra need not be a field. -/
def aaChosenPencilNorm (z s w : R) : R :=
  let q := aaPencilQuadratic z (-w) s
  q.re^2+s*q.re*q.im+w*q.im^2

theorem aaPencilQuadratic_map (f : R→+*T) (z a s : R) :
    aaPencilQuadMap f a s (aaPencilQuadratic z a s) = aaPencilQuadratic (f z) (f a) (f s) := by
  unfold aaPencilQuadratic
  rw [aaChosenPencil_map]
  simp [aaPencilQuadMap]

theorem aaChosenPencilNorm_map (f : R→+*T) (z s w : R) :
    f (aaChosenPencilNorm z s w)=aaChosenPencilNorm (f z) (f s) (f w) := by
  have h := aaPencilQuadratic_map f z (-w) s
  have hr := congrArg QuadraticAlgebra.re h
  have hi := congrArg QuadraticAlgebra.im h
  change f (aaPencilQuadratic z (-w) s).re=(aaPencilQuadratic (f z) (f (-w)) (f s)).re at hr
  change f (aaPencilQuadratic z (-w) s).im=(aaPencilQuadratic (f z) (f (-w)) (f s)).im at hi
  rw [map_neg] at hr hi
  simp only [aaChosenPencilNorm,map_add,map_mul,map_pow,hr,hi]

/-- A single chosen determinant zero at the actual U kills the norm.
This includes repeated roots of the spacing quadratic. -/
theorem aaChosenPencilNorm_of_zero (z u v : R) (h : aaChosenPencil z u v=0) :
    aaChosenPencilNorm z (u+v) (u*v)=0 := by
  let a := -(u*v)
  let s := u+v
  have root : u*u=a+s*u := by unfold a s; ring
  let f := aaPencilQuadEval a s u root
  let q := aaPencilQuadratic z a s
  have vanish : f q=0 := by
    unfold q aaPencilQuadratic
    rw [aaChosenPencil_map]
    change aaChosenPencil (z+0*u) (0+1*u) (s+(-1)*u)=0
    rw [show z+0*u=z by ring,show 0+1*u=u by ring,show s+(-1)*u=v by unfold s; ring,h]
  change q.re+q.im*u=0 at vanish
  change q.re^2+s*q.re*q.im+(u*v)*q.im^2=0
  have r : q.re^2+s*q.re*q.im+(u*v)*q.im^2=(q.re+q.im*u)*(q.re+q.im*v) := by unfold s; ring
  rw [r,vanish,zero_mul]

end Exact

variable {K : Type*} [Field K] [CharZero K]

theorem aaChosenPencilNorm_of_rows {z u v σ : K} (p : AAAlgebraicPoint z u v)
    (rows : ∀ j, aaQuadraticValue (aaMinorCoeffs z u v j) σ=0) :
    aaChosenPencilNorm z (u+v) (u*v)=0 := by
  apply aaChosenPencilNorm_of_zero
  apply pencilMinor_eq_zero _ _ σ
  intro i
  have h := aaPolyRows_vanish p rows i
  simpa only [aaQuadraticValue,mul_comm σ,mul_comm (σ^2)] using h

#print axioms aaChosenPencilNorm_map
#print axioms aaChosenPencilNorm_of_zero
#print axioms aaChosenPencilNorm_of_rows

end RKResearch.Certified.Graded.SDIRKSeven.Border
end
