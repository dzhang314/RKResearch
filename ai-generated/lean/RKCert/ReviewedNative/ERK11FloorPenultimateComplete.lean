module
public import RKCert.ReviewedNative.ERK11FloorReviewedBridge
public import RKCert.ReviewedNative.ERK11BudgetFiveNativeVisible

@[expose] public section

/-! # Full penultimate tap and early-decoder bridge at order eleven -/
namespace RKResearch.Certified.Graded.ERK11BudgetFive
open RKResearch ERK11PaidPrefix
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 16) (Fin 16) K} {b v : Fin 16 → K}

omit [CharZero K] in
lemma lateAt_ten_of_lateSix (h : LateSix v) : LateAt 10 v := by
  intro i hi
  let j : Fin 10 := ⟨i.val,hi⟩
  have eq : Fin.castLE cutTen j=i := Fin.ext rfl
  have z := congrFun h j
  change v (Fin.castLE cutTen j)=0 at z
  rwa [eq] at z

omit [CharZero K] in
lemma lateSix_of_lateAt_ten (h : LateAt 10 v) : LateSix v := by
  ext j
  exact h (Fin.castLE cutTen j) j.isLt

/-- Budget-five penultimate vanishing in *every* native grade-five late
vector of a literal sixteen-stage order-eleven explicit tableau. This
pairs the nonzero-top `R=3`/budget-four wedge with the separate missing
path argument, including equal clocks and zero taps. -/
theorem native_fin16_penultimate_zero
    (ha : ∀ i j,i≤j→A i j=0) (ho : HasOrder 11 A b)
    (hv : v∈treeSpace A 5) (h : LateSix v) : tap A b 4 v=0 := by
  by_cases z : tap A b 5 v=0
  · exact native_fin16_no_top_penultimate ha ho hv h z
  · exact native_budget_five_visible_penultimate ha ho (n:=10) (by decide) (by decide)
      hv (lateAt_ten_of_lateSix h) z

/-- Adding any multiple of the literal final coordinate does not change
this positive test. No assertion is made here that the coordinate is
itself in the rooted span. -/
theorem native_fin16_penultimate_zero_augmented
    (ha : ∀ i j,i≤j→A i j=0) (ho : HasOrder 11 A b)
    (hv : v∈treeSpace A 5) (h : LateSix v) (α : K) :
    tap A b 4 (v+α•Reverse.coordinate (Fin.last 15))=0 := by
  have late : LateAt 15 (Reverse.coordinate (K:=K) (Fin.last 15)) := by
    intro i hi
    have ne : i≠Fin.last 15 := by
      intro e
      subst i
      change 15<15 at hi
      exact (lt_irrefl _) hi
    exact @Pi.single_eq_of_ne (Fin 16) (fun _ => K) _ (Classical.decEq _) _ _ ne (1:K)
  rw [map_add,map_smul,native_fin16_penultimate_zero ha ho hv h,
    late.tap_zero ha 4 (by decide),smul_zero,add_zero]

end
end RKResearch.Certified.Graded.ERK11BudgetFive
