module
public import ERK12BetaBudgetFiveVisible
public import ERK12BetaElevenNoTop

@[expose] public section
namespace RKResearch.Certified.Graded.WeightedNative

open RKResearch Reverse ERK11PaidPrefix ERK11BudgetFive
open scoped Matrix

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 16) (Fin 16) K} {b v : Fin 16→K} {m r : ℕ}

omit [CharZero K] in
theorem beta_lateAt_ten_of_lateSix (h : LateSix v) : LateAt 10 v := by
  intro i hi
  let j : Fin 10 := ⟨i.val,hi⟩
  have eq : Fin.castLE cutTen j=i := Fin.ext rfl
  have z := congrFun h j
  change v (Fin.castLE cutTen j)=0 at z
  rwa [eq] at z

/-- The full fourth-tap gate for any shift, on a literal Fin 16
tableau with genuinely nonzero final output coefficient. Unlike the
no-top and visible branches separately, this has no assumption on
the fifth tap. -/
theorem beta_fin16_penultimate_zero
    (ha : ∀ i j,i≤j→A i j=0) (ho : HasBetaOrder m r A b) (paid : 11≤r)
    (last : b (Fin.last 15)≠0) (hv : v∈treeSpace A 5) (h : LateSix v) :
    tap A b 4 v=0 := by
  by_cases top : tap A b 5 v=0
  · exact beta_fin16_penultimate_zero_of_top_zero ha ho paid last hv h top
  · exact beta_native_budget_five_visible_penultimate ha ho (n:=10) (by decide) paid hv
      (beta_lateAt_ten_of_lateSix h) top

/-- At actual shift-one order eleven, the measured frame provides the
last physical guard. No ordinary order, fourth-read or fifth-read
visibility assumption remains. -/
theorem beta_one_fin16_penultimate_zero
    (ha : ∀ i j,i≤j→A i j=0) (ho : HasBetaOrder 1 r A b) (paid : 11≤r)
    (hv : v∈treeSpace A 5) (h : LateSix v) : tap A b 4 v=0 :=
  beta_fin16_penultimate_zero ha ho paid (beta_one_eleven_width_sixteen_frame ha ho paid).last.live hv h

#print axioms beta_fin16_penultimate_zero
#print axioms beta_one_fin16_penultimate_zero

end
end RKResearch.Certified.Graded.WeightedNative
end
