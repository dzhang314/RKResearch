module

public import Init

@[expose] public section

namespace RKResearch.ERK12SharpTail

/-- Two protected different living clocks leave at most three residual h-pools. -/
theorem threePools (raw living budget residualLiving : Nat)
    (hm : raw+living≤budget) (hb : budget≤5)
    (h2 : 2≤living) (hres : 2*residualLiving≤living)
    (hprotect : raw=3 → residualLiving=0) :
    raw+residualLiving≤3 := by omega

/-- Maximal actual cutoff; no interval disjointness for the labels is required. -/
theorem maxCutoff {Label : Type} (labels : List Label)
    (hne : labels ≠ []) (cut : Label → Nat) :
    ∃ a ∈ labels, ∀ l ∈ labels, cut l ≤ cut a := by
  induction labels with
  | nil => exact False.elim (hne rfl)
  | cons x xs ih =>
    by_cases hxs : xs = []
    · subst xs
      refine ⟨x, by simp, ?_⟩
      intro l hl
      have he : l = x := by simpa using hl
      subst l
      exact Nat.le_refl _
    · obtain ⟨a, ha, bound⟩ := ih hxs
      by_cases h : cut x ≤ cut a
      · refine ⟨a, List.mem_cons_of_mem x ha, ?_⟩
        intro l hl
        rcases List.mem_cons.mp hl with rfl | hl
        · exact h
        · exact bound l hl
      · refine ⟨x, by simp, ?_⟩
        intro l hl
        rcases List.mem_cons.mp hl with rfl | hl
        · exact Nat.le_refl _
        · have h' := bound l hl
          omega

/-- The maximal local threshold clears every label of the living image. -/
theorem afterMaxCutoff {State Label : Type} (labels : List Label)
    (hne : labels ≠ []) (cut : Label → Nat)
    (past : State → Nat → Prop) (liveAt : State → Label → Prop)
    (mono : ∀ {v a b}, a≤b → past v b → past v a)
    (localClear : ∀ l ∈ labels, ∀ v, past v (cut l) → ¬ liveAt v l) :
    ∃ a ∈ labels, ∀ v, past v (cut a) → ∀ l ∈ labels, ¬ liveAt v l := by
  obtain ⟨a, ha, hmax⟩ := maxCutoff labels hne cut
  refine ⟨a, ha, ?_⟩
  intro v hv l hl
  exact localClear l hl v (mono (hmax l hl) hv)

/-- Two surviving living unit reads are both zero once the h-active one is zero. -/
theorem finalUnitClears (b q h x y : Int) (hh : h ≠ 0) (hq : q ≠ 0)
    (hp : h*x=0) (hb : b*x+q*y=0) :
    x=0 ∧ y=0 := by
  have hx : x=0 := (Int.mul_eq_zero.mp hp).resolve_left hh
  have hy : q*y=0 := by simpa [hx] using hb
  exact ⟨hx, (Int.mul_eq_zero.mp hy).resolve_left hq⟩

theorem repeatedRemovalKeepsProtected (s p q : Nat)
    (hq : q≤s) (hp : p<q) (hneq : q≠s ∨ p+1≠s) :
    p+2≤s := by omega

#print axioms threePools
#print axioms maxCutoff
#print axioms afterMaxCutoff
#print axioms finalUnitClears
#print axioms repeatedRemovalKeepsProtected

end RKResearch.ERK12SharpTail
