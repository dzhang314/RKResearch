module

public import SDIRKSevenAABorderCoefficients
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! # The native physical pencil is the explicit audit pencil -/
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch
open scoped Matrix BigOperators

noncomputable section

variable {K : Type*} [Field K]
variable {A : Matrix (Fin 8) (Fin 8) K} {z : K}

private theorem aa_columns_of_reads (rear : Bool) (z s : K) (p : Fin 3 → Fin 3 → K)
    (distinct : Function.Injective (aaBankClock rear z s))
    (nonzero : ∀ i, aaBankSeed s i ≠ 0)
    (qRead : ∀ i, quadraticEval (aaBankClock rear z s) (p 2) i=aaBankSeed s i)
    (legRead : ∀ j : Fin 2, ∀ i : Fin 3,
      quadraticEval (aaBankClock rear z s) (p 2) i *
        quadraticEval (aaBankClock rear z s) (p (legSlot j)) i =
          legScalar j z (aaBankClock rear z s i)) :
    p=aaBankColumns rear z s := by
  have e₂ : p 2=aaBankColumns rear z s 2 := by
    apply quadraticEval_injective _ distinct
    funext i
    rw [aaBankColumns_seed,aaInterpolate_evaluate _ distinct]
    exact qRead i
  have eLeg (j : Fin 2) : p (legSlot j)=aaBankColumns rear z s (legSlot j) := by
    apply quadraticEval_injective _ distinct
    funext i
    rw [aaBankColumns_leg,aaInterpolate_evaluate _ distinct]
    apply (eq_div_iff (nonzero i)).mpr
    have h := legRead j i
    rw [qRead i] at h
    exact (mul_comm _ _).trans h
  funext i
  fin_cases i
  exacts [eLeg 0,eLeg 1,e₂]

variable [CharZero K]

/-- Within-bank arithmetic clocks and six nonzero actual seed reads
bind all of the field coefficient rows to the original tableau.
No distinctness or noncollision between the two banks is used. -/
theorem actual_aa_profiles {u v rF rR : K} (bank : LiteralBanks z A)
    (face : ArithmeticFace z u v rF rR A) :
    frontProfiles bank=aaBankColumns false z u ∧
      rearProfiles bank=aaBankColumns true z v := by
  have fclock : bankClock z A frontStage=aaBankClock false z u := by
    funext i
    exact face.frontClock i
  have rclock : bankClock z A rearStage=aaBankClock true z v := by
    funext i
    change clock z A (rearStage i)=z-(1+(i.val:K)*v)
    rw [face.rearClock]
    ring
  have fseed (i : Fin 3) : seed z A (frontStage i)=aaBankSeed u i :=
    face.frontRead.seed_eq face.u_ne i
  have rseed (i : Fin 3) : (endScale z A)⁻¹*seed z A (rearStage i)=aaBankSeed v i :=
    face.rearRead.seed_eq face.v_ne i
  have fne (i : Fin 3) : aaBankSeed u i≠0 := fseed i ▸ bank.frontNonzero i
  have rne (i : Fin 3) : aaBankSeed v i≠0 :=
    rseed i ▸ mul_ne_zero (inv_ne_zero (bank.rearNonzero 0)) (bank.rearNonzero i)
  constructor
  · apply aa_columns_of_reads false z u (frontProfiles bank) (fclock ▸ bank.frontDistinct) fne
    · intro i
      rw [←fclock]
      change quadraticEval (bankClock z A frontStage)
        (trace z A frontStage bank.frontDistinct (seedSquare z A)) i=aaBankSeed u i
      rw [evaluate_trace_square frontStage bank.frontDistinct bank.frontNonzero]
      exact fseed i
    · intro j i
      rw [←fclock]
      exact front_legendre_product bank j i
  · apply aa_columns_of_reads true z v (rearProfiles bank) (rclock ▸ bank.rearDistinct) rne
    · intro i
      rw [←rclock,evaluate_rear_seed_profile]
      exact rseed i
    · intro j i
      rw [←rclock]
      exact rear_legendre_product bank j i

/-- The only scale in the pencil is the actual terminal seed,
in the same normalization as the literal rank-one theorem. -/
theorem actual_aa_pencil {u v rF rR : K} (bank : LiteralBanks z A)
    (face : ArithmeticFace z u v rF rR A) :
    pencilColumns bank=aaPencil z u v (endScale z A) := by
  obtain ⟨F,R⟩ := actual_aa_profiles bank face
  unfold pencilColumns
  rw [F,R]
  let x := aaBankColumns false z u
  let y := aaBankColumns true z v
  let σ := endScale z A
  funext c d
  fin_cases c
  · change y 0 d-σ*x 0 d=y 0 d+σ*(-x 0 d)
    ring
  · change y 1 d-σ*x 1 d=y 1 d+σ*(-x 1 d)
    ring
  · change x 2 d-σ*y 2 d=x 2 d+σ*(-y 2 d)
    ring

#print axioms actual_aa_profiles
#print axioms actual_aa_pencil

end
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
