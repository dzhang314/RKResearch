module
public import ERK12WidthEighteenBoundaryTrace
public import ERK12RawProtectedFiveHReads
public import ERK12LocalizedReciprocalCalibration
public import ERK12WidthEighteenSaturatedRead
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse ERK11PaidPrefix ERK11BudgetFive ERK12.ProtectedPools
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- True one-clock support binds every paid unary response to the
same ordinary read. This is a test on original E6, not on a
rooted grade of the shortened system. -/
theorem actual_sharp_localized_tap_model
    (ho : HasOrder 12 A b) {v : Fin 18→K} (grade : v∈treeSpace A 6)
    {a : K} (localized : ∀ i,v i≠0 → reflectedClock A i=a)
    (k : ℕ) (pay : k≤5) :
    tap A b k v=row b v*a^k/(k.factorial:K) := by
  have weighted : clockMoment b (reflectedClock A) v k=row b v*a^k := by
    simp only [clockMoment,row_apply,dotProduct,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    by_cases nz : v i≠0
    · rw [localized i nz]
      ring
    · have z : v i=0 := not_ne_iff.mp nz
      rw [z,mul_zero,mul_zero,zero_mul]
  have value := native_clockMoment (q:=k) ho grade (by omega)
  rw [weighted] at value
  apply (eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))).mpr
  simpa only [mul_comm] using value.symm

/-- With both original protected successors retained, an actual
off-endpoint localized grade-six read cannot be supported in the
true five exterior positions. The strict finite trace is supplied
only by original HasOrder and chronological linear descent. -/
theorem actual_sharp_no_localized_retained_exterior
    (strict : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (Q : SharpPaidRetraction A b) {cut : Fin 18} (C : SharpRetainedCut Q.kept cut) :
    ¬ SharpLocalizedExteriorRead Q cut := by
  rintro ⟨a,v,nonEnd,grade,support,localized,mass⟩
  have tail : ∀ i∉retainedAtOrAfter Q.kept cut,v i=0 := by
    intro i off
    exact support i (fun inside=>off (Finset.mem_erase.mp inside).2)
  let e := sharpSixEmbed C
  let M := physicalSliceMatrix e Q.reduced
  let w := readPhysical e v
  let Y := readPhysical e (reflectedClock A)
  let H := readPhysical e (quadraticSeed A b)
  let b' := readPhysical e b
  have receipt : ProtectedSixPaidTrace M b' Y H w ∧ ∀ k,tap M b' k w=tap A b k v :=
    actual_sharp_six_paid_trace strict ho f6 Q C grade tail
  obtain ⟨paid,agree⟩ := receipt
  have model (k : ℕ) (small : k≤5) : tap M b' k w=row b v*a^k/(k.factorial:K) := by
    rw [agree]
    exact actual_sharp_localized_tap_model ho grade localized k small
  have c2 := model 2 (by decide)
  have c3 := model 3 (by decide)
  have c4 := model 4 (by decide)
  have c5 := model 5 (by decide)
  change tap M b' 2 w=row b v*a^2/(2:K) at c2
  change tap M b' 3 w=row b v*a^3/(6:K) at c3
  change tap M b' 4 w=row b v*a^4/(24:K) at c4
  change tap M b' 5 w=row b v*a^5/(120:K) at c5
  have live : tap M b' 5 w≠0 := by
    rw [c5]
    exact div_ne_zero (mul_ne_zero mass (pow_ne_zero _ nonEnd))
      (by exact_mod_cast (by decide : (120:ℕ)≠0))
  obtain ⟨r2,r3⟩ := localized_five_reciprocal_exact mass nonEnd c2 c3 c4 c5
  rcases raw_protected_five_reciprocal_either_zero paid.strict live paid.penH paid.endH
    paid.clock paid.comm paid.hEarly paid.hComm with zero | zero
  · rw [r2] at zero
    exact (div_ne_zero (by exact_mod_cast (by decide : (5:ℕ)≠0)) (pow_ne_zero _ nonEnd)) zero
  · rw [r3] at zero
    exact (div_ne_zero (by exact_mod_cast (by decide : (15:ℕ)≠0)) (pow_ne_zero _ nonEnd)) zero

/-- Only the genuine distinct-active Newton tail remains after
paid saturation under no-living-spill or living-clock injectivity.
Every original row before the exact cut is still present. This
does not assert exclusion of those guards or of all f6=7. -/
theorem actual_sharp_distinct_active_paid_tail
    (strict : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (conditions : NoLivingSpill A b ∨ LiveClockInjective A b) :
    ∃ Q : SharpPaidRetraction A b, Q.TailDeletionsOnly ∧
      ∃ cut, SaturatedRawTail Q cut ∧ (∀ i : Fin 18,i<cut → i∈Q.kept) ∧
        (∀ i∈sharpRetainedExterior Q cut,quadraticSeed A b i≠0) ∧
        Set.InjOn (reflectedClock A) (sharpRetainedExterior Q cut : Set (Fin 18)) := by
  obtain ⟨Q,tidy,cut,saturated,earlier⟩ := actual_sharp_saturated_paid_tail strict ho f6 conditions
  have split := actual_sharp_saturated_read_split strict ho f6 conditions Q saturated
  exact ⟨Q,tidy,cut,saturated,earlier,
    split.resolve_right (actual_sharp_no_localized_retained_exterior strict ho f6 Q saturated.physical)⟩

#print axioms actual_sharp_localized_tap_model
#print axioms actual_sharp_no_localized_retained_exterior
#print axioms actual_sharp_distinct_active_paid_tail

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
