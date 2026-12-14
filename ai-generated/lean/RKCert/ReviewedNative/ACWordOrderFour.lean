module

public import RKCert.ReviewedNative.ACWordSeparation
import RKCert.ReviewedNative.FiniteOrderCheck
import Lean.Elab.Tactic.Omega

public section

namespace RKResearch.Certified.Graded

open RKResearch FiniteRootedTree RKResearch.Certified
open scoped FiniteRootedTree Matrix

/-- Through order four, the only reviewed tree not in literal word syntax
differs from a word by the order of two children at the root. -/
theorem HasACWordOrder.hasOrder_four {ι R : Type*} [Fintype ι] [CommSemiring R]
    {p : ℕ} {A : Matrix ι ι R} {b : ι → R} (h : HasACWordOrder p A b)
    (hp : 4 ≤ p) : HasOrder 4 A b := by
  intro t ht
  change (t.order : ℕ) ≤ 4 at ht
  have pay := ht.trans hp
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt t.order.pos)
  have hs : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  have mem : t ∈ [0,1,2,3].flatMap treesOfOrderSucc :=
    List.mem_flatMap.mpr ⟨n, by simpa using hs, (mem_treesOfOrderSucc n t).mpr hn⟩
  let t₂ : FiniteRootedTree := leaf ◂ leaf
  let u := leaf ◂ t₂
  let v := t₂ ◂ leaf
  have hu : ACWordTree u := .primitive (.clock .leaf)
  have hv : ACWordTree v := .clock (.clock .leaf)
  have e : t = leaf ∨ t = t₂ ∨ t = u ∨ t = v ∨ t = leaf ◂ u ∨ t = leaf ◂ v ∨
      t = t₂ ◂ t₂ ∨ t = u ◂ leaf ∨ t = v ◂ leaf := by
    simpa [t₂,u,v,treesOfOrderSucc.eq_1,treesOfOrderSucc.eq_2,List.finRange_succ,or_assoc] using mem
  rcases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h _ .leaf pay
  · exact h _ (.clock .leaf) pay
  · exact h _ hu pay
  · exact h _ hv pay
  · exact h _ (.primitive hu) pay
  · exact h _ (.primitive hv) pay
  · have eΦ : Φ (t₂ ◂ t₂) A = Φ (u ◂ leaf) A := Φ_branch_swap leaf leaf t₂ A
    have ef : ((t₂ ◂ t₂).factorial : ℕ) = ((u ◂ leaf).factorial : ℕ) := rfl
    rw [ef, eΦ]
    exact h _ (.clock hu) hp
  · exact h _ (.clock hu) pay
  · exact h _ (.clock hv) pay

end RKResearch.Certified.Graded
