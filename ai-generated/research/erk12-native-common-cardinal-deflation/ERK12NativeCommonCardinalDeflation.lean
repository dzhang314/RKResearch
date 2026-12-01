module
public import ERK12NativeCoprimeAnchoredNumerator
public import ERK12NativeCardinalDegree
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12
open Polynomial CardinalPair
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- The exact paid cardinal of a true common model root is the
anchored deflation of the original quintic, in its verified scale. -/
theorem cardinal_input_original_deflation (g : K) (root : originalLobattoClockD g=0) :
    ((X:K[X])-C g)*cardinalInput g=
      C ((132:K)^3)*X*originalLobattoPolynomial := by
  letI : Infinite K := Infinite.of_injective (fun n : ℕ=>(n:K)) Nat.cast_injective
  apply eq_of_infinite_eval_eq
  have values : { x : K | (((X:K[X])-C g)*cardinalInput g).eval x=
      (C ((132:K)^3)*X*originalLobattoPolynomial).eval x }=Set.univ := by
    ext x
    simp only [Set.mem_ofPred_eq,Set.mem_univ,iff_true]
    have r := root
    simp only [originalLobattoClockD] at r
    simp only [eval_mul,eval_sub,eval_X,eval_C,original_lobatto_poly_eval,
      cardinalInput,eval_add,eval_monomial,cardinalQ0,cardinalQ1,cardinalQ2,cardinalQ3,
      originalLobattoClockD]
    linear_combination -((132:K)^3*x)*r
  rw [values]
  exact Set.infinite_univ

/-- Bounded actual head companion for a genuine common cardinal:
no division by Q or by a derivative at the common clock is used. -/
theorem common_cardinal_head_companion (Q : K[X]) {g : K} (zero : Q.eval g=0)
    {r : ℕ} (qdeg : Q.natDegree≤r) :
    ∃ p : K[X],p.degree<(r:WithBot ℕ) ∧
      ((X:K[X])-C g)*p= -(C ((132:K)^3)*Q) := by
  have dvd : ((X:K[X])-C g)∣Q := dvd_iff_isRoot.mpr zero
  obtain ⟨V,rep⟩ := dvd
  let p := -(C ((132:K)^3)*V)
  have bd : p.degree<(r:WithBot ℕ) := by
    by_cases z : V=0
    · simp [p,z]
    have x0 : ((X:K[X])-C g)≠0 := X_sub_C_ne_zero g
    have d := qdeg
    rw [rep,natDegree_mul x0 z,natDegree_X_sub_C] at d
    have pd : p.natDegree≤V.natDegree := by
      dsimp only [p]; rw [natDegree_neg]
      exact natDegree_C_mul_le _ _
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (show p.natDegree<r by omega))
  refine ⟨p,bd,?_⟩
  rw [rep]
  dsimp only [p]
  ring

#print axioms cardinal_input_original_deflation
#print axioms common_cardinal_head_companion
end
end RKResearch.Certified.Graded.ERK12
end
