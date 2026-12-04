module

public import RKCert.ReviewedNative.SDIRK8LocalSquareTransport
import Mathlib.Tactic.Ring

@[expose] public section

namespace RKResearch.Certified.Graded.FiveCoordinate.Local
open CausalFour FrontRead RearRead CubicReads
open scoped Matrix
variable {K : Type*} [Field K] {s : ℕ} (A : Matrix (Fin s) (Fin s) K) (b : Fin s→K) (g : K)

theorem ordinary_binding (q : Fin 5→Fin s) :
    rawMatrix (mat A) (hop A g) (diag (nodes A)) 1 q=
      sample q 1 (appendColumn (fun k=>volterra A (forwardInputs A g k)) ((D2 A)^2)):=by
  have c1 : diag (nodes A) (1:Fin s→K)=nodes A:=by funext i;exact mul_one _
  have c2 : diag (nodes A) (nodes A)=(nodes A)^2:=by funext i;exact (pow_two (nodes A i)).symm
  have eq : inputs (hop A g) (diag (nodes A)) 1=forwardInputs A g:=by
    simp only [inputs,forwardInputs,c1,c2]
  have de : second (mat A) (diag (nodes A)) 1=D2 A:=by simp only [second,c1,c2,quadratic_column]
  ext i j
  refine Fin.lastCases ?_ (fun k=>?_) j
  · simp only [rawMatrix,sample,appendColumn,Matrix.of_apply,Fin.lastCases_last,de,Pi.one_apply,
      div_one,one_mul,Pi.pow_apply]
  · simp only [rawMatrix,sample,appendColumn,Matrix.of_apply,Fin.lastCases_castSucc,eq,Pi.one_apply,div_one,one_mul]
    rfl

theorem signed_binding (q : Fin 5→Fin s) :
    rawMatrix (reverseStep A 0) (reverseStep A g) (reverseMark A 0) b q=
      signedMatrix A b q (reverseInputs A b g):=rfl

theorem signed_full (v : Fin s→K) : reverseStep A 0 v=reverseStep A g v+g • v:=by
  ext i
  simp only [step_at,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem signed_clock (v : Fin s→K) : reverseMark A 0 v=(1-nodes A)*v:=by
  funext i
  change (1-0-nodes A i)*v i=(1-nodes A i)*v i
  rw [sub_zero]

end RKResearch.Certified.Graded.FiveCoordinate.Local
