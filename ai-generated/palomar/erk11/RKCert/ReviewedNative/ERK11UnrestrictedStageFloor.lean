module
public import RKCert.ReviewedNative.ERK11NewtonSingleDetector

@[expose] public section

/-! # Unrestricted native explicit order-eleven stage floor -/
namespace RKResearch.Certified.Graded.ERK11BudgetFive
open RKResearch ERK11PaidPrefix Reverse
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 16) (Fin 16) K} {b : Fin 16→K}

private lemma firstSeed_zero_beta (z : firstSeed A b=0) :
    (mat A.transpose^1) b=reflectedStageWeight A b 1 := by
  have h := z
  change reflectedStageRow A b 0=0 at h
  have bb : reflectedStageWeight A b 0=b := by ext i; simp [reflectedStageWeight]
  rw [reflectedStageRow,bb,Nat.zero_add,Nat.cast_one,one_smul,sub_eq_zero] at h
  exact h

/-- Literal shifted detector read at row fifteen. The mark is row
sixteen, and its weight in the shift-one tap is exactly zero. -/
private lemma marked_detector_terminal (ha : ∀ i j,i≤j→A i j=0) (z : firstSeed A b=0) :
    quadraticSeed A b (detectorTerminal 4 (by decide)) =
      -(((mat A.transpose^1) b) (detectorTerminal 4 (by decide))*physicalY A (10+4)) := by
  let t : Fin 16 := detectorTerminal 4 (by decide)
  have tt : t.val=14 := rfl
  have bβ := firstSeed_zero_beta z
  have B (i : Fin 16) (il : t < i) : reflectedStageWeight A b 1 i=0 := by
    have ie : i=Fin.last 15 := Fin.ext (by change i.val=15;have :=i.isLt;have e : t.val < i.val:=il;omega)
    rw [ie,←bβ]
    exact beta_tap_row_last_zero ha (by decide)
  have az := transpose_tail_zero ha B (i:=t) le_rfl
  change (A.transpose *ᵥ reflectedStageWeight A b 1) t=0 at az
  change reflectedStageRow A b 1 t=-(((mat A.transpose^1) b) t*physicalY A 14)
  rw [reflectedStageRow,bβ,physicalY_at A _ (by decide)]
  simp only [Pi.sub_apply,Pi.smul_apply,az,smul_zero,zero_sub,reflectedStageWeight,pow_one]
  change -(b t*(reflectedClock A t)^(1+1))=-(b t*reflectedClock A t*reflectedClock A t)
  rw [show 1+1=2 by decide,pow_two]
  ring

/-- There is no strictly explicit sixteen-stage tableau with the native
reviewed rooted-tree order eleven, without any simplifying assumption,
quadrature sign restriction, or requirement on repeated clocks. -/
theorem no_order_eleven_fin16 (ha : ∀ i j,i≤j→A i j=0) (ho : HasOrder 11 A b) : False := by
  obtain ⟨z,zero,chart⟩|⟨last,chart⟩|⟨last,ℓ,zero,chart⟩ := native_clock_chart ha ho
  · have supp (i : Fin 16) (il : 10+4+1 ≤ i.val) : quadraticSeed A b i=0 := by
      have iE : i=Fin.last 15 := Fin.ext (by change i.val=15;have := i.isLt;omega)
      rwa [iE]
    exact native_single_detector_false ha ho (L:=4) (m:=1) (by decide) (by decide) (by decide)
      chart supp (marked_detector_terminal ha z)
  · have supp (i : Fin 16) (il : 10+5+1 ≤ i.val) : firstSeed A b i=0 := by
      have := i.isLt
      omega
    have e : firstSeed A b (detectorTerminal 5 (by decide)) =
        -(((mat A.transpose^0) b) (detectorTerminal 5 (by decide))*physicalY A (10+5)) := by
      have ee : detectorTerminal 5 (by decide)=Fin.last 15 := by decide
      rw [ee,physicalY_at A _ (by decide)]
      change reflectedStageRow A b 0 (Fin.last 15)=-(b (Fin.last 15)*reflectedClock A (Fin.last 15))
      rw [native_seed_last ha 0,show 0+1=1 by decide,pow_one]
    exact native_single_detector_false ha ho (L:=5) (m:=0) (by decide) (by decide) (by decide) chart supp e
  · exact native_invariant_detector_false ha ho chart last zero

/-- Unrestricted mathematical floor, now stated on the actual reviewed
order predicate and proved in native Lean. -/
theorem order_eleven_at_least_seventeen {s : ℕ} {T : Matrix (Fin s) (Fin s) K} {w : Fin s→K}
    (ha : ∀ i j,i≤j→T i j=0) (ho : HasOrder 11 T w) : 17≤s := by
  have h := order_eleven_at_least_sixteen ha ho
  by_contra! small
  have e : s=16 := by omega
  subst s
  exact no_order_eleven_fin16 ha ho

end
end RKResearch.Certified.Graded.ERK11BudgetFive
