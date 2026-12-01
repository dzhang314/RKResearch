module
public import RKCert.ReviewedNative.ERKOrderTwelveEndpoint
public import RKCert.ReviewedNative.TerminalCapacity
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse
open scoped Matrix

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- The last physical weight is nonzero at the native order-twelve
eighteen-stage floor. A zero would permit a literal strict prefix
of length seventeen retaining all original ordinary rooted orders. -/
theorem actual_width_eighteen_last_physical_weight_ne_zero
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b) :
    b (Fin.last 17)≠0 := by
  intro z
  have tail (i : Fin 18) (hi : (17 : ℕ) ≤ i.val) : b i=0 := by
    have e : i=Fin.last 17 := Fin.ext (by
      change i.val=17
      have lim := i.isLt
      omega)
    rw [e]
    exact z
  let cut : 17≤18 := by decide
  have pref := prefix_hasOrder_of_suffix_zero strict ho cut tail
  have low : 18≤17 := pref.erk_order_twelve_stages_field (prefix_strict_lower strict cut)
  exact (by decide : ¬18≤17) low

/-- Consequently every actual last-active index is the original
last physical index. No earlier zero stage has been erased. -/
theorem actual_width_eighteen_last_active_eq_last
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    {t : Fin 18} (last : LastActive b t) : t=Fin.last 17 :=
  le_antisymm (Fin.le_last t) (not_lt.mp fun later=>
    actual_width_eighteen_last_physical_weight_ne_zero strict ho (last.after _ later))

/-- The native floor therefore pays the physical terminal witness
without splitting by the pure rank or reverse alignment. -/
theorem actual_width_eighteen_physical_lastActive
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b) :
    LastActive b (Fin.last 17) :=
  ⟨actual_width_eighteen_last_physical_weight_ne_zero strict ho,
    fun i after=>(not_lt_of_ge (Fin.le_last i) after).elim⟩

#print axioms actual_width_eighteen_last_physical_weight_ne_zero
#print axioms actual_width_eighteen_last_active_eq_last
#print axioms actual_width_eighteen_physical_lastActive

end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
