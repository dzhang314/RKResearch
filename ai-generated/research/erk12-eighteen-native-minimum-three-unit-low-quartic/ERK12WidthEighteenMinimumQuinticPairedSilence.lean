module
public import ERK12WidthEighteenMinimumQuinticOneSpare
public import ERK12WidthEighteenMinimumQuinticLocalizedNoEigen
public import ERK12WidthEighteenMinimumRankThreeScores
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.Endpoint.WeightedClock
open scoped Matrix Classical
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

private theorem one_spare_degree_lt_five_nat_le {P : K[X]} (degree : P.degree<(5:WithBot ℕ)) :
    P.natDegree≤4 := by
  by_cases zero : P=0
  · simp [zero]
  · exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt zero).mpr degree)

/-- The two genuine quartics share the single raw-cleared spare
annihilator. Its affine localization is impossible by original
E5/E6 fibre agreement. Four genuine live active labels then
force the common raw polynomial to vanish identically. -/
theorem actual_minimum_quintic_spare_paired_quartic_silent
    (strict : ∀ i k,i≤k → A i k=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) {t : Fin 18}
    (D : MinimumAlignedDelayed A b t) (F : MinimumDelayedVisibleGrowth A b t)
    {r : ℕ} {U : Submodule K (Fin 18→K)} {head : Fin 18→K}
    (Head : MinimumLiveHead A r U head)
    (T : Finset K) (four : 4≤T.card)
    (active : ∀ a∈T,∃ i : Fin 18,b i≠0 ∧ nodes A i≠1 ∧ quadraticSeed A b i≠0 ∧
      reflectedClock A i=a)
    (w : Fin 18→K) (w4 : w∈zeroSpace A 4) (yw4 : diag (reflectedClock A) w∈zeroSpace A 4) :
    ∀ i,quadraticSeed A b i*w i=0 := by
  let y := reflectedClock A
  let h := quadraticSeed A b
  obtain ⟨γ,γn,γs,γraw,split⟩ := actual_minimum_quintic_quartics_paid_one_spare strict ho f6 D F
  obtain ⟨P,dp,a,ep⟩ := split w w4
  obtain ⟨Q,dq,d,eq⟩ := split (diag y w) yw4
  have p4 := one_spare_degree_lt_five_nat_le dp
  have q4 := one_spare_degree_lt_five_nat_le dq
  have xp5 : (X*P).natDegree≤5 := by
    apply natDegree_mul_le.trans
    rw [natDegree_X]
    omega
  let R := weightedSites y (minimumInternalH A b)
  have r6 : 6≤R.card := (actual_minimum_delayed_visible_internal_raw_census strict ho f6 F).2
  have fw (i : Fin 18) : h i*w i=P.eval (y i)*h i+a*γ i := by
    simpa only [diag_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,weightedEval_apply] using congrFun ep i
  have fy (i : Fin 18) : h i*(y i*w i)=Q.eval (y i)*h i+d*γ i := by
    simpa only [diag_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,weightedEval_apply] using congrFun eq i
  have polynomial : Q=X*P := by
    apply sub_eq_zero.mp
    apply eq_zero_of_degree_lt_of_eval_finset_eq_zero R
    · have degree : (Q-X*P).natDegree≤5 := (natDegree_sub_le _ _).trans (max_le (q4.trans (by decide)) xp5)
      have bound : (Q-X*P).natDegree<R.card := by omega
      exact (degree_le_natDegree (p:=Q-X*P)).trans_lt (by exact_mod_cast bound)
    · intro x hx
      obtain ⟨i,hi,atX⟩ := mem_weightedSites.mp hx
      change y i=x at atX
      obtain ⟨i0,bi,nh⟩ := minimum_internal_h_active hi
      have zero := γraw i i0 bi
      have p := fw i
      have q := fy i
      rw [zero,mul_zero,add_zero] at p q
      have scalar : Q.eval (y i)*h i=(y i*P.eval (y i))*h i := by
        rw [←q,mul_assoc,←p]
        ring
      have atR : Q.eval (y i)=y i*P.eval (y i) := mul_right_cancel₀ nh scalar
      rw [eval_sub,eval_mul,eval_X,←atX,atR,sub_self]
  have aff (i : Fin 18) : (a*y i-d)*γ i=0 := by
    have q := fy i
    rw [polynomial,eval_mul,eval_X] at q
    calc
      (a*y i-d)*γ i = y i*(P.eval (y i)*h i+a*γ i)-
          (y i*P.eval (y i)*h i+d*γ i) := by ring
      _ = 0 := by rw [←fw i,←q]; ring
  have az : a=0 := by
    by_contra an
    apply γn
    apply actual_minimum_quintic_no_localized_terminal_zero ho D Head γs (a:=d/a)
    intro i off
    have v : a*y i-d≠0 := by
      intro zero
      apply off
      apply (eq_div_iff an).mpr
      rw [mul_comm]
      exact sub_eq_zero.mp zero
    exact (mul_eq_zero.mp (aff i)).resolve_left v
  have pzero : P=0 := by
    by_contra nz
    have p3 : P.natDegree≤3 := by
      rw [polynomial,natDegree_X_mul nz] at q4
      omega
    have bound : P.natDegree<T.card := by omega
    apply nz
    apply eq_zero_of_degree_lt_of_eval_finset_eq_zero T
      ((degree_le_natDegree (p:=P)).trans_lt (by exact_mod_cast bound))
    intro x hx
    obtain ⟨i,bi,off,hn,atX⟩ := active x hx
    change y i=x at atX
    have pure := F.pure_off_unit (zeroSpace_mono A (by decide : 4≤6) w4) bi off
    have p := fw i
    rw [az,zero_mul,add_zero,pure,mul_zero,atX] at p
    exact (mul_eq_zero.mp p.symm).resolve_right hn
  intro i
  have p := fw i
  simp only [pzero,eval_zero,az,zero_mul,add_zero] at p
  exact p

#print axioms actual_minimum_quintic_spare_paired_quartic_silent

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
