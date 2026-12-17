module

import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # A unique-large-factor induction for graded pairings

This is just the combinatorial peeling step. The applications supply the
low-low pairing and the two terminal rules for already-low inputs. -/

namespace RKResearch.Certified.HalfGradePairPeeling

universe u

/-- Binary stage expressions with tagged primitive advances. -/
inductive Profile (Op : Type u) : Type u
  | seed : Profile Op
  | advance : Op → Profile Op → Profile Op
  | product : Profile Op → Profile Op → Profile Op

namespace Profile

/-- A primitive costs one; a pointwise product adds its input grades. -/
def grade {Op : Type u} : Profile Op → Nat
  | .seed => 0
  | .advance _ a => grade a + 1
  | .product a b => grade a + grade b

end Profile

open Profile

/-- The local transfer rules for a symmetric graded pairing.
The terminal rules require only low input profiles, not a model for the
higher operation on those inputs. -/
structure Rules {Op : Type u} (adjoint : Op → Op)
    (Paired : Profile Op → Profile Op → Prop) (half budget : Nat) : Prop where
  symm : ∀ a b, Paired a b → Paired b a
  low : ∀ a b, a.grade ≤ half → b.grade ≤ half →
    a.grade + b.grade ≤ budget → Paired a b
  closeAdvance : ∀ o a b, a.grade ≤ half → b.grade ≤ half →
    (advance o a).grade + b.grade ≤ budget → Paired (advance o a) b
  closeProduct : ∀ a b c, a.grade ≤ half → b.grade ≤ half → c.grade ≤ half →
    (product a b).grade + c.grade ≤ budget → Paired (product a b) c
  moveAdvance : ∀ o a b, (advance o a).grade + b.grade ≤ budget →
    Paired a (advance (adjoint o) b) → Paired (advance o a) b
  moveProductLeft : ∀ a b c, (product a b).grade + c.grade ≤ budget →
    Paired a (product b c) → Paired (product a b) c
  moveProductRight : ∀ a b c, (product a b).grade + c.grade ≤ budget →
    Paired b (product a c) → Paired (product a b) c

variable {Op : Type u} {adjoint : Op → Op}
    {Paired : Profile Op → Profile Op → Prop} {half budget : Nat}

/-- Peel one profile against a low test. Whenever a child remains
large, moving a primitive or the other product factor keeps the test low. -/
theorem Rules.of_low_test (rules : Rules adjoint Paired half budget)
    (split : budget ≤ 2 * half + 1) (a b : Profile Op)
    (hb : b.grade ≤ half) (paid : a.grade + b.grade ≤ budget) : Paired a b := by
  induction a generalizing b with
  | seed =>
    exact rules.low _ _ (by simp [Profile.grade]) hb paid
  | advance o a ih =>
    by_cases ha : a.grade ≤ half
    · exact rules.closeAdvance o a b ha hb paid
    · apply rules.moveAdvance _ _ _ paid
      simp only [Profile.grade] at paid
      apply ih
      · simp only [Profile.grade]
        omega
      · simp only [Profile.grade]
        omega
  | product a c ihA ihC =>
    by_cases ha : a.grade ≤ half
    · by_cases hc : c.grade ≤ half
      · exact rules.closeProduct a c b ha hc hb paid
      · apply rules.moveProductRight _ _ _ paid
        simp only [Profile.grade] at paid
        apply ihC
        · simp only [Profile.grade]
          omega
        · simp only [Profile.grade]
          omega
    · apply rules.moveProductLeft _ _ _ paid
      simp only [Profile.grade] at paid
      apply ihA
      · simp only [Profile.grade]
        omega
      · simp only [Profile.grade]
        omega

/-- With a half-grade budget there cannot be two large profiles. -/
theorem Rules.all_paid (rules : Rules adjoint Paired half budget)
    (split : budget ≤ 2 * half + 1) (a b : Profile Op)
    (paid : a.grade + b.grade ≤ budget) : Paired a b := by
  by_cases hb : b.grade ≤ half
  · exact rules.of_low_test split a b hb paid
  · exact rules.symm b a (rules.of_low_test split b a (by omega) (by omega))

end RKResearch.Certified.HalfGradePairPeeling
