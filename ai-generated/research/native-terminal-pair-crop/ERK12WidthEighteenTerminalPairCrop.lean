module

public import ERKTerminalPairCrop
public import RKCert.ReviewedNative.ERKOrderTwelveEndpoint

@[expose] public section

/-! # An original width-18 final pair would crop to ordinary width 16 -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- This actual-width bridge earns the original last weight; the crop
comes from ordinary order twelve, not rank or alignment assumptions. -/
theorem actual_width_eighteen_paid_terminal_pair_crops
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (nonunit : reflectedClock A (Fin.last 17)≠0)
    {v : Fin 18 → K} (paid : v∈treeSpace A 9)
    (late : ∀ i : Fin 18,i.val<16 → v i=0) (nv : v (Fin.last 17)≠0) :
    ∃ w : Fin 16 → K, HasOrder 11 (prefixMatrix A (by decide : 16≤18)) w := by
  have live : b (Fin.last 17)≠0 := by
    intro z
    have suffix (i : Fin 18) (hi : 17 ≤ i.val) : b i=0 := by
      have e : i=Fin.last 17 := Fin.ext (by change i.val=17; have := i.isLt; omega)
      exact e.symm ▸ z
    let hk : 17≤18 := by decide
    have small := prefix_hasOrder_of_suffix_zero strict ho hk suffix
    exact (by decide : ¬18≤17) (small.erk_order_twelve_stages_field (prefix_strict_lower strict hk))
  exact paid_nonunit_terminal_pair_order_crop (m:=16) strict ho (by decide)
    live nonunit paid late nv

/-- A conditional native join taking precisely the independently
published ordinary-order-eleven width-sixteen exclusion as input.
No claim about a solver, weighted order, or additional profile is made. -/
theorem actual_width_eighteen_paid_terminal_pair_false
    (floor11 : ∀ (T : Matrix (Fin 16) (Fin 16) K) (w : Fin 16 → K),
      (∀ i j,i≤j → T i j=0) → HasOrder 11 T w → False)
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (nonunit : reflectedClock A (Fin.last 17)≠0)
    {v : Fin 18 → K} (paid : v∈treeSpace A 9)
    (late : ∀ i : Fin 18,i.val<16 → v i=0) (nv : v (Fin.last 17)≠0) : False := by
  obtain ⟨w,ord⟩ := actual_width_eighteen_paid_terminal_pair_crops strict ho nonunit paid late nv
  exact floor11 _ w (prefix_strict_lower strict (by decide : 16≤18)) ord

#print axioms actual_width_eighteen_paid_terminal_pair_crops
#print axioms actual_width_eighteen_paid_terminal_pair_false

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
