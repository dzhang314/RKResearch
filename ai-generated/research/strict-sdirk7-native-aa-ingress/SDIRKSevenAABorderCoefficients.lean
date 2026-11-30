module

public import SDIRKSevenScalarProjection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Literal arithmetic A/A coefficient pencil and its nine rows -/
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch
open scoped BigOperators Matrix

noncomputable section

variable {K : Type*} [Field K]

/-- The two other indices, in the ascending order used by the exact
finite audit. This depends on the literal physical bank, not on a
test for equal clock values. -/
def aaOthers (i : Fin 3) : Fin 2 → Fin 3 :=
  ![![1,2],![0,2],![0,1]] i

def aaCardinalDen (x : Fin 3 → K) (i : Fin 3) : K :=
  (x i-x (aaOthers i 0))*(x i-x (aaOthers i 1))

def aaCardinalNum (x : Fin 3 → K) (i : Fin 3) : Fin 3 → K :=
  let y := x (aaOthers i 0)
  let w := x (aaOthers i 1)
  ![y*w,-(y+w),1]

def aaLagrange (x : Fin 3 → K) (i : Fin 3) : Fin 3 → K :=
  (aaCardinalDen x i)⁻¹ • aaCardinalNum x i

theorem aaCardinalDen_ne_zero (x : Fin 3 → K) (hx : Function.Injective x) (i : Fin 3) :
    aaCardinalDen x i ≠ 0 := by
  have h : ∀ (i:Fin 3) (j:Fin 2), i ≠ aaOthers i j := by decide
  exact mul_ne_zero (sub_ne_zero.mpr (fun e => h i 0 (hx e)))
    (sub_ne_zero.mpr (fun e => h i 1 (hx e)))

theorem aaLagrange_evaluate (x : Fin 3 → K) (i j : Fin 3) :
    quadraticEval x (aaLagrange x i) j =
      (x j-x (aaOthers i 0))*(x j-x (aaOthers i 1))/(aaCardinalDen x i) := by
  rw [quadraticEval_apply,Fin.sum_univ_three]
  let y := x (aaOthers i 0)
  let w := x (aaOthers i 1)
  change (x j)^0*((aaCardinalDen x i)⁻¹*(y*w))+
    (x j)^1*((aaCardinalDen x i)⁻¹*(-(y+w)))+
    (x j)^2*((aaCardinalDen x i)⁻¹*1) =
    (x j-y)*(x j-w)/(aaCardinalDen x i)
  rw [div_eq_mul_inv]
  ring

theorem aaLagrange_delta (x : Fin 3 → K) (hx : Function.Injective x) (i j : Fin 3) :
    quadraticEval x (aaLagrange x i) j = if j=i then 1 else 0 := by
  rw [aaLagrange_evaluate]
  have census : ∀ i j : Fin 3, j=i ∨ j=aaOthers i 0 ∨ j=aaOthers i 1 := by decide
  rcases census i j with e|e|e
  · subst j
    rw [if_pos rfl]
    change aaCardinalDen x i/aaCardinalDen x i=1
    exact div_self (aaCardinalDen_ne_zero x hx i)
  · have ne : j ≠ i := fun hj => ((by decide : ∀ i : Fin 3, aaOthers i 0 ≠ i) i) (e.symm.trans hj)
    rw [if_neg ne]
    simp [e]
  · have ne : j ≠ i := fun hj => ((by decide : ∀ i : Fin 3, aaOthers i 1 ≠ i) i) (e.symm.trans hj)
    rw [if_neg ne]
    simp [e]

/-- The exact three-cardinal coefficient computation used in the
finite-field audit, with no abstract inverse in its definition. -/
def aaInterpolate (x y : Fin 3 → K) : Fin 3 → K :=
  ∑ i : Fin 3, y i • aaLagrange x i

theorem aaInterpolate_evaluate (x : Fin 3 → K) (hx : Function.Injective x) (y : Fin 3 → K) :
    quadraticEval x (aaInterpolate x y)=y := by
  funext j
  rw [aaInterpolate,map_sum,Finset.sum_apply]
  simp only [map_smul,Pi.smul_apply,smul_eq_mul,aaLagrange_delta x hx]
  simp [mul_ite,eq_comm]

def aaBankClock (rear : Bool) (z s : K) (i : Fin 3) : K :=
  if rear then z-localClock s i else localClock s i

def aaBankSeed (s : K) (i : Fin 3) : K :=
  arithmeticH s (localClock s i)/arithmeticH s 1

/-- Columns L₃/q, L₄/q, and q, interpolated in the physical
variable in each of the two banks separately. -/
def aaBankColumns (rear : Bool) (z s : K) : Fin 3 → Fin 3 → K :=
  let x := aaBankClock rear z s
  let q := aaBankSeed s
  ![aaInterpolate x (fun i => legScalar 0 z (x i)/q i),
    aaInterpolate x (fun i => legScalar 1 z (x i)/q i),
    aaInterpolate x q]

theorem aaBankColumns_leg (rear : Bool) (z s : K) (j : Fin 2) :
    aaBankColumns rear z s (legSlot j) =
      aaInterpolate (aaBankClock rear z s)
        (fun i => legScalar j z (aaBankClock rear z s i)/aaBankSeed s i) := by
  fin_cases j <;> rfl

theorem aaBankColumns_seed (rear : Bool) (z s : K) :
    aaBankColumns rear z s 2=aaInterpolate (aaBankClock rear z s) (aaBankSeed s) := rfl

/-- A pencil entry is represented by its constant and linear
coefficients in the true terminal seed scale. -/
def aaAffine (z u v : K) (col deg : Fin 3) : K × K :=
  let f := aaBankColumns false z u col deg
  let r := aaBankColumns true z v col deg
  if col=2 then (f,-r) else (r,-f)

def aaAffineEval (l : K × K) (σ : K) : K := l.1 + σ*l.2

def aaPencil (z u v σ : K) (col deg : Fin 3) : K :=
  aaAffineEval (aaAffine z u v col deg) σ

def aaAffineProduct (l m : K × K) : Fin 3 → K :=
  ![l.1*m.1,l.1*m.2+l.2*m.1,l.2*m.2]

def aaPair (i : Fin 3) : Fin 3 × Fin 3 :=
  ![(0,1),(0,2),(1,2)] i

/-- The nine coefficient rows, in the same nested order (column pair,
coefficient-index pair) as the original finite audit. -/
def aaMinorCoeffs (z u v : K) (key : Fin 3 × Fin 3) : Fin 3 → K :=
  let c := aaPair key.1
  let d := aaPair key.2
  aaAffineProduct (aaAffine z u v c.1 d.1) (aaAffine z u v c.2 d.2) -
    aaAffineProduct (aaAffine z u v c.1 d.2) (aaAffine z u v c.2 d.1)

def aaQuadraticValue (f : Fin 3 → K) (σ : K) : K := f 0+σ*f 1+σ^2*f 2

theorem aaMinorCoeffs_eval (z u v σ : K) (key : Fin 3 × Fin 3) :
    let c := aaPair key.1
    let d := aaPair key.2
    aaQuadraticValue (aaMinorCoeffs z u v key) σ =
      aaPencil z u v σ c.1 d.1 * aaPencil z u v σ c.2 d.2 -
        aaPencil z u v σ c.1 d.2 * aaPencil z u v σ c.2 d.1 := by
  let a := aaAffine z u v (aaPair key.1).1 (aaPair key.2).1
  let b := aaAffine z u v (aaPair key.1).2 (aaPair key.2).2
  let c := aaAffine z u v (aaPair key.1).1 (aaPair key.2).2
  let d := aaAffine z u v (aaPair key.1).2 (aaPair key.2).1
  change (a.1*b.1-c.1*d.1)+σ*((a.1*b.2+a.2*b.1)-(c.1*d.2+c.2*d.1))+
    σ^2*(a.2*b.2-c.2*d.2) =
      (a.1+σ*a.2)*(b.1+σ*b.2)-(c.1+σ*c.2)*(d.1+σ*d.2)
  ring

/-- Three independent coefficient rows cannot all annihilate the
formal vector (1, σ, σ²). No degree-two leading pivot is assumed. -/
theorem aa_three_rows_det_zero (p q r : Fin 3 → K) (σ : K)
    (hp : aaQuadraticValue p σ=0) (hq : aaQuadraticValue q σ=0)
    (hr : aaQuadraticValue r σ=0) : det3Vec p q r=0 := by
  unfold aaQuadraticValue at hp hq hr
  have pp : p 0= -σ*p 1-σ^2*p 2 := by linear_combination hp
  have qq : q 0= -σ*q 1-σ^2*q 2 := by linear_combination hq
  have rr : r 0= -σ*r 1-σ^2*r 2 := by linear_combination hr
  unfold det3Vec
  rw [pp,qq,rr]
  ring

#print axioms aaInterpolate_evaluate
#print axioms aaMinorCoeffs_eval
#print axioms aa_three_rows_det_zero

end
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
