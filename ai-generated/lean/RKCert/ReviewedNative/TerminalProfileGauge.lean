module

public import RKResearch.OrderConditions
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Rescale a single stage toward another stage that agrees on low rooted profiles.
The order-doubling endpoint uses the actual trusted rooted-tree weight vector. -/
namespace RKResearch.Certified.TerminalProfileGauge
open FiniteRootedTree
open scoped FiniteRootedTree Matrix

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- Change just one coordinate, preserving its chosen reference coordinate. -/
def mix (a : R) (j s : ι) (x : ι → R) : ι → R :=
  fun i => if i = s then (1-a)*x j+a*x s else x i

def mixMatrix (a : R) (j s : ι) : Matrix ι ι R :=
  fun i => if i = s then Pi.single j (1-a) + Pi.single s a else Pi.single i 1

omit [Fintype ι] in
theorem mix_at (a : R) (j s : ι) (x : ι → R) :
    mix a j s x s = (1-a)*x j+a*x s := by simp [mix]

omit [Fintype ι] in
theorem mix_away (a : R) (j s : ι) (x : ι → R) {i : ι} (hi : i ≠ s) :
    mix a j s x i = x i := by simp [mix, hi]

theorem mixMatrix_mulVec (a : R) (j s : ι) (x : ι → R) :
    mixMatrix a j s *ᵥ x = mix a j s x := by
  funext i
  change (if i = s then Pi.single j (1-a) + Pi.single s a else Pi.single i 1) ⬝ᵥ x = _
  by_cases hi : i = s
  · subst i
    rw [ite_eq_left rfl, add_dotProduct, single_dotProduct, single_dotProduct, mix_at]
  · rw [ite_eq_right hi, single_dotProduct, one_mul, mix_away _ _ _ _ hi]

omit [Fintype ι] in
theorem mix_one (a : R) (j s : ι) : mix a j s (1 : ι → R) = 1 := by
  funext i
  by_cases hi : i = s
  · subst i
    rw [mix_at]
    change (1-a)*1+a*1=1
    ring
  · rw [mix_away _ _ _ _ hi]

omit [Fintype ι] in
theorem mix_cancel {a k : R} (hu : k*a=1) {j s : ι} (hjs : j ≠ s) (x : ι → R) :
    mix k j s (mix a j s x) = x := by
  funext i
  by_cases hi : i = s
  · subst i
    rw [mix_at, mix_at, mix_away _ _ _ _ hjs]
    calc
      (1-k)*x j+k*((1-a)*x j+a*x s) = (1-k*a)*x j+(k*a)*x s := by ring
      _ = x s := by rw [hu]; ring
  · rw [mix_away _ _ _ _ hi, mix_away _ _ _ _ hi]

omit [Fintype ι] in
theorem mix_mul_of_agree (a : R) (j s : ι) (x y : ι → R)
    (h : x s = x j ∨ y s = y j) :
    mix a j s (x*y) = mix a j s x * mix a j s y := by
  funext i
  change mix a j s (x*y) i = mix a j s x i * mix a j s y i
  by_cases hi : i = s
  · subst i
    rw [mix_at, mix_at, mix_at]
    change (1-a)*(x j*y j)+a*(x s*y s) = _
    rcases h with h | h <;> rw [h] <;> ring
  · rw [mix_away _ _ _ _ hi, mix_away _ _ _ _ hi, mix_away _ _ _ _ hi]
    rfl

def change (a k : R) (j s : ι) (A : Matrix ι ι R) : Matrix ι ι R :=
  mixMatrix a j s * A * mixMatrix k j s

theorem change_act {a k : R} (hu : k*a=1) {j s : ι} (hjs : j ≠ s)
    (A : Matrix ι ι R) (x : ι → R) :
    change a k j s A *ᵥ mix a j s x = mix a j s (A *ᵥ x) := by
  simp only [change, ← Matrix.mulVec_mulVec, mixMatrix_mulVec, mix_cancel hu hjs]

/-- Low-profile agreement implies conjugacy of every individual rooted vector through twice
the agreeing tree order, not just of a linear word or a scalar moment. -/
theorem phi_change {a k : R} (hu : k*a=1) {j s : ι} (hjs : j ≠ s)
    (A : Matrix ι ι R) (p : ℕ)
    (agree : ∀ v : FiniteRootedTree, (v.order : ℕ) ≤ p → Φ v A s = Φ v A j)
    (t : FiniteRootedTree) :
    (t.order : ℕ) ≤ 2*p → Φ t (change a k j s A) = mix a j s (Φ t A) := by
  induction t with
  | leaf =>
    intro _
    simpa only [Φ] using (mix_one a j s).symm
  | butcherProduct v w ihv ihw =>
    intro ht
    have ht' : (v.order : ℕ)+(w.order : ℕ) ≤ 2*p := by simpa only [order, PNat.add_coe] using ht
    have hv : (v.order : ℕ) ≤ 2*p := by omega
    have hw : (w.order : ℕ) ≤ 2*p := by omega
    have hp : (v.order : ℕ) ≤ p ∨ (w.order : ℕ)+1 ≤ p := by omega
    have hprod : Φ v A s = Φ v A j ∨ (A *ᵥ Φ w A) s = (A *ᵥ Φ w A) j := by
      rcases hp with h | h
      · exact Or.inl (agree v h)
      · right
        have ht0 : ((leaf ◂ w).order : ℕ) ≤ p := by
          simpa only [order, PNat.add_coe, PNat.one_coe, Nat.add_comm 1] using h
        simpa [Φ] using agree (leaf ◂ w) ht0
    simp only [Φ, ihv hv, ihw hw, change_act hu hjs]
    exact (mix_mul_of_agree a j s _ _ hprod).symm

theorem elementary_change {a k : R} (hu : k*a=1) {j s : ι} (hjs : j ≠ s)
    (A : Matrix ι ι R) (b : ι → R) (p : ℕ)
    (agree : ∀ v : FiniteRootedTree, (v.order : ℕ) ≤ p → Φ v A s = Φ v A j)
    (t : FiniteRootedTree) (ht : (t.order : ℕ) ≤ 2*p) :
    (b ᵥ* mixMatrix k j s) ⬝ᵥ Φ t (change a k j s A) = b ⬝ᵥ Φ t A := by
  rw [phi_change hu hjs A p agree t ht, ← Matrix.dotProduct_mulVec,
    mixMatrix_mulVec, mix_cancel hu hjs]

theorem hasOrder_change {a k : R} (hu : k*a=1) {j s : ι} (hjs : j ≠ s)
    (A : Matrix ι ι R) (b : ι → R) (p n : ℕ)
    (agree : ∀ v : FiniteRootedTree, (v.order : ℕ) ≤ p → Φ v A s = Φ v A j)
    (hn : n ≤ 2*p) (ho : HasOrder n A b) :
    HasOrder n (change a k j s A) (b ᵥ* mixMatrix k j s) := by
  intro t ht
  rw [elementary_change hu hjs A b p agree t (le_trans ht hn)]
  exact ho t ht

end RKResearch.Certified.TerminalProfileGauge
end
