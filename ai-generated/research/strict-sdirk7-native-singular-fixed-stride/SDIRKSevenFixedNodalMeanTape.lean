module
public import SDIRKSevenSingularFixedProgram
public import SDIRKSevenVisibleGhostTapeSound
public import SDIRKSevenAACoeffEval
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open Polynomial
open scoped Polynomial BigOperators

noncomputable section
variable {A K : Type*} [Arithmetic A] [Field K] [CharZero K]
local instance : Arithmetic K := ringArith K
local instance : Arithmetic K[X] := ringArith K[X]
variable (f : ProgramMap A K)

/-- The coefficient interpretation into actual polynomials. -/
def fixedMapC : ProgramMap A K[X] :=
  ⟨fun v=>C (f.f v),fun n=>by rw [f.int,map_intCast],
    fun a b=>by rw [f.add,map_add], fun a b=>by rw [f.mul,map_mul],
    fun a=>by rw [f.neg,map_neg],fun a=>by
      rw [f.inv]
      change C (0:K)=0
      exact map_zero C⟩

theorem fixedMapC_coeff (l : List A) (n : Nat) :
    (coeffEval (fixedMapC f).f (X:K[X]) l).coeff n=f.f (l[n]?.getD (numR 0)) := by
  induction l generalizing n with
  | nil => simp [coeffEval,ProgramMap.num,native_num]
  | cons a l ih =>
    change ((C (f.f a))+X*coeffEval (fixedMapC f).f X l).coeff n=_
    rw [coeff_add]
    cases n with
    | zero => simp [coeff_X_mul_zero]
    | succ n =>
      simp only [coeff_C_succ,coeff_X_mul,zero_add,List.getElem?_cons_succ]
      exact ih n

theorem fixedNodalCoeffs_read (m : List A) :
    coeffEval (fixedMapC f).f (X:K[X]) (fixedNodalCoeffs m)=
      (m.map (fun a=>X-C (f.f a))).prod := by
  induction m with
  | nil =>
    change coeffEval (fixedMapC f).f (X:K[X]) [numR 1]=1
    simp [coeffEval,ProgramMap.num,native_num]
  | cons a m ih =>
    change coeffEval (fixedMapC f).f X (coeffProduct [-a,numR 1] (fixedNodalCoeffs m))=
      (X-C (f.f a))*(m.map (fun a=>X-C (f.f a))).prod
    rw [ev_product,ih]
    have F : coeffEval (fixedMapC f).f (X:K[X]) [-a,numR 1]=X-C (f.f a) := by
      simp [coeffEval,fixedMapC,ProgramMap.neg,ProgramMap.num,native_num]
      ring
    rw [F]

/-- Exact 420-scaled mean in a six-factor nodal program. Runtime integer
division appears only in the seven fixed rational clearing constants. -/
theorem fixedMeanSix_read (z : A) (m : List A) :
    f.f (fixedMeanSix z m)=420*∑ i : Fin 7,
      ((m.map (fun a=>(X:K[X])-C (f.f a))).prod).coeff i.val*
        ((f.f z)^i.val/(i.val+1:K)) := by
  unfold fixedMeanSix
  rw [ghostSum_read f,Finset.mul_sum]
  simp only [List.map_ofFn,List.sum_ofFn,Function.comp_apply,ProgramMap.mul,ProgramMap.power,
    ProgramMap.num,native_num,native_pow,←fixedNodalCoeffs_read f m,fixedMapC_coeff]
  apply Finset.sum_congr rfl
  intro i _
  fin_cases i <;> norm_num <;> ring

#print axioms fixedNodalCoeffs_read
#print axioms fixedMeanSix_read
end
end RKResearch.Certified.MixedResidue.AAFour
end
