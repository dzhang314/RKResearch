module
public import ERK12BetaOneNewtonPayment
public import RKCert.ReviewedNative.ERK11NewtonNativeSupport
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.WeightedNative

open RKResearch Reverse ERK11PaidPrefix ERK11BudgetFive
open scoped Matrix
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 16) (Fin 16) K} {b : Fin 16→K} {r : ℕ}

omit [CharZero K] in
private theorem beta_one_weighted_seed_final (ha : ∀ i j,i≤j→A i j=0) :
    betaSeed A b 1 0 (Fin.last 15)=-(b (Fin.last 15)*reflectedClock A (Fin.last 15)) := by
  have z : mat A.transpose (reflectedStageWeight A b 0) (Fin.last 15)=0 :=
    transpose_tail_zero (t:=Fin.last 15) ha
      (fun i hi=>(not_lt_of_ge (Fin.le_last i) hi).elim) le_rfl
  simp only [betaSeed,Pi.sub_apply,Pi.smul_apply,z,smul_zero,zero_sub,
    reflectedStageWeight,Nat.zero_add,pow_one]

/-- The exact unmarked Newton payload from the original shift-one order.
Either the stopped true A-tap has shift two or the true reweighted row
retains shift one; each cuts to eleven physical rows and has nine
weighted rooted levels, contradicting the reviewed weighted-nine floor. -/
theorem beta_one_newton_frame_impossible {v : Fin 16→K}
    (N : NativeNewtonFrame A b 5 (betaSeed A b 1 0) 0 v)
    (ha : ∀ i j,i≤j→A i j=0) (ho : HasBetaOrder 1 r A b) (paid : 11≤r)
    (hv : v∈treeSpace A 5) (live : b (Fin.last 15)≠0)
    (off : reflectedClock A (Fin.last 15)≠0) (vpen : tap A b 4 v=0) : False := by
  let t := Fin.last 15
  let y := reflectedClock A t
  let h := betaSeed A b 1 0
  have yLive : y≠0 := off
  have hAt : h t=-(b t*y) := beta_one_weighted_seed_final ha
  have gammaLast : N.γ 0 5≠0 := by
    change row b (N.v 5)≠0
    have l : LateAt t.val (N.v 5) := N.chronology 5 (by decide)
    rw [row_when_tail_is_zero b _ t l (fun i hi=>((not_lt_of_ge (Fin.le_last i)) hi).elim)]
    exact mul_ne_zero live (N.leading 5 (by decide))
  have words := beta_one_newton_chain_paid N ha ho paid hv
  have pen : chainRead N.a (N.γ 0) 4 0=0 := by
    rw [←beta_one_newton_chain_read N ha 4 0,N.initial]
    exact vpen
  have short (w : Fin 16→K) (m : ℕ) (small : m≤2)
      (ord : HasBetaOrder m 9 A w)
      (reads : ∀ j,1≤j → j≤5 → row w (N.v j)=0) : False := by
    have tail := row_zero_late_from_newton N w (by intro z;omega) reads
    let len : 11≤16 := by decide
    have o := prefix_hasBeta_of_suffix_zero ha ord len tail
    exact (by decide : ¬ (12≤11)) (weighted_nine_at_least_twelve (s:=10)
      (prefix_strict_lower ha len) o small (by decide))
  rcases one_detector_shift_mask (by decide : 1≤5) gammaLast words N.distinct with all | stop
  · have shifts := one_detector_shift_forced (by decide : 1≤5) gammaLast words all pen
    have zeros := beta_one_newton_interior_zero N ha ho paid hv all shifts
    let ρ := b+(1/y)•h
    have rowEq (w : Fin 16→K) : row ρ w=row b w+(1/y)*row h w := by
      simp only [ρ,row_apply,add_dotProduct,smul_dotProduct,smul_eq_mul]
    have hAnn : h∈annih (treeSpace A 9) := betaSeed_annih ho 9 0 (by omega)
    have ord10 : HasBetaOrder 1 10 A ρ := by
      intro u fee
      have mem : normTree A u∈treeSpace A 9 :=
        (treeSpace A 9).smul_mem _ (Φ_mem_treeSpace A u (by omega))
      rw [rowEq,mem_annih.mp hAnn _ mem,mul_zero,add_zero]
      exact ho u (by omega)
    have lastρ : ρ t=0 := by
      change b t+(1/y)*h t=0
      rw [hAt]
      field_simp [yLive] <;> ring
    apply short ρ 1 (by decide) (fun u fee=>ord10 u (by omega))
    intro j jp j5
    by_cases jl : j<5
    · have hj : N.v j∈treeSpace A 9 := treeSpace_mono A (by omega) (N.paid hv j5)
      rw [rowEq,mem_annih.mp hAnn _ hj,mul_zero,add_zero]
      exact zeros j jp jl
    · have e : j=5 := by omega
      subst j
      have l : LateAt t.val (N.v 5) := N.chronology 5 (by decide)
      rw [row_when_tail_is_zero ρ _ t l (fun i hi=>((not_lt_of_ge (Fin.le_last i)) hi).elim),
        lastρ,zero_mul]
  · let next := mat A.transpose b
    have ord : HasBetaOrder 2 9 A next := by
      simpa only [pow_one,next] using beta_order_of_own_tap ho 1 9 (by omega)
    apply short next 2 (by decide) ord
    intro j jp j5
    change row ((mat A.transpose^1) b) (N.v j)=0
    rw [row_tap_eq,beta_one_newton_chain_read N ha 1 j,chainRead]
    by_cases jl : j<5
    · rw [stop j jp jl,zero_mul]
    · have eq : j=5 := by omega
      rw [eq,N.zeroFiveLast rfl,zero_mul]

#print axioms beta_one_newton_frame_impossible

end
end RKResearch.Certified.Graded.WeightedNative
end
