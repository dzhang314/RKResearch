module
public import ERK12WidthEighteenLiteralPaidPools
public import ERK12WidthEighteenRawCoreExactRank
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.Endpoint.WeightedClock ERK11BudgetFive ERK12.ProtectedPools
open scoped Matrix BigOperators Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

omit [CharZero K] in
private theorem all_pool_sites_subset_active {s : ℕ} (h y v : Fin s → K) :
    allPoolSites h y v ⊆ weightedSites y h := by
  intro z hz
  have nz := (Finset.mem_filter.mp hz).2
  obtain ⟨i,atZ,active⟩ := clockPool_live_witness nz
  exact mem_weightedSites.mpr ⟨i,(mul_ne_zero_iff.mp active).1,atZ⟩

/-- At no more than five active full h clocks, the paid original
tests separate all h pools of 1 and every literal quintic pure.
The fifth test on the quintic uses its true clock advance in E6. -/
theorem actual_sharp_five_h_clock_pools
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (few : (weightedSites (reflectedClock A) (quadraticSeed A b)).card ≤ 5) :
    (∀ z,clockCharge (quadraticSeed A b) (reflectedClock A) (1:Fin 18→K) z=0) ∧
      ∀ v ∈ zeroSpace A 5,∀ z,clockCharge (quadraticSeed A b) (reflectedClock A) v z=0 := by
  let y := reflectedClock A
  let h := quadraticSeed A b
  have sep (v : Fin 18→K) := clock_pools_zero_of_moments h y v 5
    ((Finset.card_le_card (all_pool_sites_subset_active h y v)).trans few)
  constructor
  · apply sep
    intro n small
    let P := ((1:K[X])-X)^n
    have d0 : ((1:K[X])-X).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
    have dP : P.natDegree ≤ 6 := by
      have hP : P.natDegree ≤ n*((1:K[X])-X).natDegree := natDegree_pow_le
      exact hP.trans ((Nat.mul_le_mul_left n d0).trans (by simpa using (show n ≤ 6 by omega)))
    let v := evalNodes A P
    have test := (actual_sharp_E6_iff_h_marks strict ho f6 v).mp (evalNodes_mem_treeSpace A P dP) (0:Fin 4)
    rw [sharp_h_mark_eq_clockMoment] at test
    change clockMoment h y v 0=0 at test
    have same : clockMoment h y v 0=clockMoment h y (1:Fin 18→K) n := by
      simp only [clockMoment,row_apply,dotProduct,pow_zero,one_mul,Pi.one_apply,mul_one,v,P,
        evalNodes_apply,eval_pow,eval_sub,eval_one,eval_X,y,reflectedClock,Pi.sub_apply]
    rwa [same] at test
  · intro v v5
    apply sep
    intro n small
    have vE5 := zeroSpace_le_treeSpace A 5 v5
    by_cases notTop : n < 4
    · have e := (actual_sharp_E6_iff_h_marks strict ho f6 v).mp
        (treeSpace_mono A (by decide : 5 ≤ 6) vE5) ⟨n,notTop⟩
      rw [sharp_h_mark_eq_clockMoment] at e
      exact e
    have nt : n=4 := by omega
    have vE6 : diag y v ∈ treeSpace A 6 := reflectedClock_treeSpace A 5 vE5
    have e := (actual_sharp_E6_iff_h_marks strict ho f6 (diag y v)).mp vE6 (3:Fin 4)
    rw [sharp_h_mark_eq_clockMoment] at e
    change clockMoment h y (diag y v) 3=0 at e
    rw [nt]
    have same : clockMoment h y (diag y v) 3=clockMoment h y v 4 := by
      simp only [clockMoment,row_apply,dotProduct,diag_apply]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rwa [same] at e

/-- On the same five-clock hypothesis, all separate ordinary
pools of a true quintic also vanish: its entire B row is h
times a single degree-at-most-three clock polynomial. There
is no restriction to one representative per clock. -/
theorem actual_sharp_five_h_ordinary_quintic_pools
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (few : (weightedSites (reflectedClock A) (quadraticSeed A b)).card ≤ 5)
    {v : Fin 18→K} (vF : v ∈ zeroSpace A 5) :
    ∀ z,clockCharge b (reflectedClock A) v z=0 := by
  let y := reflectedClock A
  let h := quadraticSeed A b
  have inW := paid_pure_weighted_image (m:=5) (n:=6) ho
    (by decide) (Submodule.mem_map_of_mem vF)
  rw [(actual_sharp_reverse_h_band strict ho f6).2.1] at inW
  obtain ⟨P,_,rep⟩ := mem_weightedBand.mp inW
  intro x
  have first := (actual_sharp_five_h_clock_pools strict ho f6 few).1 x
  have eq : clockCharge b y v x=P.eval x * clockCharge h y (1:Fin 18→K) x := by
    simp only [clockCharge,row_apply,dotProduct,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases atX : y i=x
    · have e := congrFun rep i
      rw [weightedEval_apply,diag_apply] at e
      change P.eval (y i)*h i=b i*v i at e
      rw [atX] at e
      simp only [clockPart,ite_eq_left atX,Pi.one_apply,mul_one]
      exact e.symm
    · simp only [clockPart,ite_eq_right atX,mul_zero]
  rw [eq,first,mul_zero]

#print axioms actual_sharp_five_h_clock_pools
#print axioms actual_sharp_five_h_ordinary_quintic_pools
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
