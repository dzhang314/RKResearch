module

public import SDIRKSevenAAFourSpecialProjection
public import SDIRKSevenAAFourProgramMap
public import SDIRKSevenResidueSound
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open RKResearch.Certified.Graded.SDIRKSeven.Border
open RKResearch.Certified.CoefficientResultant

noncomputable section

@[implicit_reducible] def ringArith (R : Type*) [CommRing R] : Arithmetic R where
  toIntCast := inferInstance
  toAdd := inferInstance
  toMul := inferInstance
  toNeg := inferInstance
  inv := fun _ => 0

section Ring
variable {R : Type*} [CommRing R]
local instance : Arithmetic R := ringArith R

@[simp] private theorem rNum (n : Nat) : (numR n:R)=(n:R) := by
  change ((Int.ofNat n:Int):R)=(n:R)
  exact Int.cast_natCast n

@[simp] private theorem rSub (a b : R) : subR a b=a-b := by
  change a+(-b)=a-b
  exact (sub_eq_add_neg a b).symm

@[simp] private theorem rPow (a : R) (n : Nat) : powR a n=a^n := by
  induction n with
  | zero => simp [powR]
  | succ d ih => simp [powR,ih,pow_succ'] <;> rfl

private theorem rDoubleH (u x : R) : pDoubleH u x=aaDoubleH u x := by
  simp [pDoubleH,aaDoubleH] <;> rfl

private theorem rLeg (j : Fin 2) (z x : R) : pLeg j z x=aaRawLeg j z x := by
  by_cases h : j=0 <;> simp [pLeg,aaRawLeg,h] <;> rfl

private theorem rClock (u : R) (i : Fin 3) : pClock u i=aaRawClock u i := by
  simp [pClock,aaRawClock] <;> rfl

private theorem rDet (a b c : Fin 3→R) : pDet a b c=aaRawDet a b c := by
  simp [pDet,aaRawDet] <;> rfl

private theorem rD (j : Fin 2) (z u v : R) : pD j z u v=aaRawD j z u v := by
  simp only [pD,aaRawD,rDet,rDoubleH,rClock,rLeg,rPow,rSub]

/-- The finite program uses the raw determinant itself, not a
precomputed content division or the high-degree H projection. -/
theorem raw_program_ring (z u v : R) : pRaw z u v=aaRawProjection z u v := by
  simp only [pRaw,aaRawProjection,rD]

end Ring

variable {K : Type*} [Field K]
local instance : Arithmetic K := fieldOps K

@[simp] private theorem kNum (n : Nat) : (numR n:K)=(n:K) := by
  change ((Int.ofNat n:Int):K)=(n:K)
  exact Int.cast_natCast n

@[simp] private theorem kSub (a b : K) : subR a b=a-b := (sub_eq_add_neg _ _).symm

@[simp] private theorem kDiv (a b : K) : divR a b=a/b := (div_eq_mul_inv _ _).symm

@[simp] private theorem kPow (a : K) (n : Nat) : powR a n=a^n := by
  induction n with
  | zero => simp [powR,numR]
  | succ d ih => simp [powR,ih,pow_succ']

private theorem horner_field (z : K) (a : List Int) : horner z a=aaIntHorner z a := by
  induction a with
  | nil => simp [horner,aaIntHorner,numR,fieldOps]
  | cons c a ih =>
    change (c:K)+z*horner z a=(c:K)+z*aaIntHorner z a
    rw [ih]

private theorem bihorner_field (z s : K) (a : List (List Int)) :
    bihorner z s a=a.foldr (fun p t => aaIntHorner z p+s*t) 0 := by
  induction a with
  | nil => simp [bihorner,numR,fieldOps]
  | cons c a ih =>
    change horner z c+s*bihorner z s a=aaIntHorner z c+s*a.foldr
      (fun p t=>aaIntHorner z p+s*t) 0
    rw [horner_field,ih]

set_option maxHeartbeats 3500000 in
theorem qValues_field (s z : K) : qValues s z=aaSymQ s z := by
  funext i
  rw [qValues,bihorner_field]
  fin_cases i <;> norm_num [qCoeffs,aaSymQ,aaIntHorner,List.foldr] <;> ring

set_option maxHeartbeats 3500000 in
theorem bareValues_field (s z : K) : bareValues s z=aaSymBare s z := by
  funext i
  rw [bareValues,bihorner_field]
  fin_cases i <;> norm_num [bareCoeffs,aaSymBare,aaIntHorner,List.foldr] <;> ring

private theorem den_field (s z : K) :
    wDen (qValues s z) (bareValues s z)=aaWDen s z := by
  rw [qValues_field,bareValues_field]
  unfold wDen wEdge aaWDen cubicFiberMinor cubicBezout coeffWedge
  simp only [kSub] <;> rfl

private theorem num_field (s z : K) :
    wNum (qValues s z) (bareValues s z)=aaWNum s z := by
  rw [qValues_field,bareValues_field]
  unfold wNum wEdge aaWNum cubicFiberNumerator cubicBezout coeffWedge
  simp only [kSub] <;> rfl

private def pairRingMap (s w : K) :
    @ProgramMap (K×K) (QuadraticAlgebra K (-w) s) (pairOps s w) (ringArith _) := by
  letI : Arithmetic (K×K) := pairOps s w
  letI : Arithmetic (QuadraticAlgebra K (-w) s) := ringArith _
  refine ⟨fun p=>⟨p.1,p.2⟩,?_,?_,?_,?_,?_⟩
  · intro n
    apply QuadraticAlgebra.ext
    · change (n:K)=((n:QuadraticAlgebra K (-w) s)).re
      simp
    · change (numR 0:K)=((n:QuadraticAlgebra K (-w) s)).im
      simp
  · intro x y
    rfl
  · intro x y
    apply QuadraticAlgebra.ext
    · change x.1*y.1 + -(w*x.2*y.2)=x.1*y.1+(-w)*x.2*y.2
      ring
    · rfl
  · intro x
    rfl
  · intro x
    apply QuadraticAlgebra.ext
    all_goals change (numR 0:K)=0
    all_goals simp

theorem norm_program_field (s z w : K) :
    pNorm s z w=aaRawQuadraticNorm z (-w) s := by
  let D := @pRaw _ (pairOps s w) (z,numR 0) (numR 0,numR 1) (s,-numR 1)
  have e := @pRaw_map _ _ (pairOps s w) (ringArith (QuadraticAlgebra K (-w) s))
    (pairRingMap s w) (z,numR 0) (numR 0,numR 1) (s,-numR 1)
  change (⟨D.1,D.2⟩:QuadraticAlgebra K (-w) s)=
    @pRaw _ (ringArith (QuadraticAlgebra K (-w) s)) ⟨z,numR 0⟩ ⟨numR 0,numR 1⟩ ⟨s,-numR 1⟩ at e
  simp only [kNum,Nat.cast_zero,Nat.cast_one] at e
  rw [raw_program_ring] at e
  change (⟨D.1,D.2⟩:QuadraticAlgebra K (-w) s)=aaRawQuadratic z (-w) s at e
  have a := congrArg QuadraticAlgebra.re e
  have b := congrArg QuadraticAlgebra.im e
  change D.1=(aaRawQuadratic z (-w) s).re at a
  change D.2=(aaRawQuadratic z (-w) s).im at b
  change (D.1 ⇈ 2)+s*D.1*D.2+w*(D.2 ⇈ 2)=aaRawQuadraticNorm z (-w) s
  rw [kPow,kPow,a,b]
  unfold aaRawQuadraticNorm
  ring

/-- The exact two finite outputs are the units in the original A/A
elimination, with no unexplained scaling of either polynomial. -/
theorem fourGates_field (s z : K) :
    fourGates s z=(aaWDen s z,aaRawQuadraticNorm z (-(aaWNum s z/aaWDen s z)) s) := by
  simp only [fourGates,den_field,num_field,kDiv,norm_program_field]

#print axioms raw_program_ring
#print axioms fourGates_field

end
end RKResearch.Certified.MixedResidue.AAFour
end
