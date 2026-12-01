module
public import ERK12WidthEighteenMinimumThreeUnitHull
public import ERK12WeightXOneMinusXFixedFive
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Polynomial RKCert.Endpoint CardinalPair
open scoped Matrix Classical BigOperators
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→ K}

/-- Actual three-unit clocks have the exact fixed five-root
interior and the genuine unit pool is 1/42. Only original
unweighted and polynomial weighted rooted grades are used. -/
theorem actual_minimum_three_unit_lobatto_grid
    (strict : ∀ i k,i ≤ k → A i k=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (D : MinimumAlignedDelayed A b t)
    (F : MinimumDelayedVisibleGrowth A b t) (three : (minimumLivingUnit A b).card=3) :
    (∀ i∈minimumLivingOffUnit A b,i≠0 → originalLobattoClockD (nodes A i)=0) ∧
      (∑ i∈minimumLivingUnit A b,b i)=(1/42:K) := by
  let Q := minimumLiveThreeUnitHull A b
  obtain ⟨monic,degree,roots,paid⟩ := actual_minimum_three_unit_hull_moments strict ho f6 last D F three
  have qEq : Q=C ((132:K)⁻¹)*fixedLobattoFive K := fixed_lobatto_five_of_paid_moments monic degree paid
  change ∀ i∈minimumLivingOffUnit A b,i≠0 → Q.eval (nodes A i)=0 at roots
  have interior (i : Fin 18) (iS : i∈minimumLivingOffUnit A b) (ne0 : i≠0) :
      originalLobattoClockD (nodes A i)=0 := by
    have q := roots i iS ne0
    rw [qEq,eval_mul,eval_C,fixed_lobatto_five_eval] at q
    exact (mul_eq_zero.mp q).resolve_left (inv_ne_zero (by norm_num))
  refine ⟨interior,?_⟩
  let S := minimumLivingUnit A b
  let P : K[X] := X*fixedLobattoFive K
  have dP : P.natDegree≤ 6 :=
    natDegree_mul_le_of_le (by simp : (X:K[X]).natDegree≤ 1) fixed_lobatto_five_natDegree_le
  have z (i : Fin 18) (no : i∉S) : b i*P.eval (nodes A i)=0 := by
    by_cases bi : b i=0
    · rw [bi,zero_mul]
    · have off : nodes A i≠1 := fun c=>no ((minimum_mem_living_unit i).mpr ⟨bi,c⟩)
      by_cases i0 : i=0
      · rw [i0,minimum_strict_origin_clock_zero strict]
        simp [P]
      · have e := interior i ((minimum_mem_living_off_unit i).mpr ⟨bi,off⟩) i0
        simp [P,fixed_lobatto_five_eval,e]
  have one (i : Fin 18) (yes : i∈S) : P.eval (nodes A i)=1 := by
    have e := ((minimum_mem_living_unit i).mp yes).2
    rw [e]
    norm_num [P,fixed_lobatto_five_eval,originalLobattoClockD]
  have same : (∑ i∈S,b i*P.eval (nodes A i))=∑ i,b i*P.eval (nodes A i) :=
    Finset.sum_subset (Finset.subset_univ _) (fun i _ no=>z i no)
  have indicated : (∑ i∈S,b i*P.eval (nodes A i))=∑ i∈S,b i := by
    apply Finset.sum_congr rfl
    intro i yes
    rw [one i yes,mul_one]
  have claim := probe_evalNodes ho P 0 (by omega)
  simp only [probe,row_apply,dotProduct,pow_zero,mul_one,evalNodes_apply,one_mul] at claim
  rw [←same,indicated] at claim
  exact claim.trans fixed_lobatto_five_weight_x_moment

#print axioms actual_minimum_three_unit_lobatto_grid

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
