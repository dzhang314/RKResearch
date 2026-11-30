module

public import Init

@[expose] public section

namespace RKResearch.PaidHeadMultiplier

def mark {ι K : Type} [Mul K] (r v : ι → K) : ι → K :=
  fun i => r i * v i

def annihilates {ι K : Type} [Zero K]
    (evaluate : (ι → K) → (ι → K) → K)
    (bank : (ι → K) → Prop) (r : ι → K) : Prop :=
  ∀ x, bank x → evaluate r x = 0

theorem marked_annihilator
    {ι K : Type} [Mul K] [Zero K]
    {evaluate : (ι → K) → (ι → K) → K}
    {small large : (ι → K) → Prop} {h v : ι → K}
    (hpaid : annihilates evaluate large h)
    (multiplication_paid : ∀ x, small x → large (mark v x))
    (adjoint_product : ∀ x, evaluate (mark h v) x = evaluate h (mark v x)) :
    annihilates evaluate small (mark h v) := by
  intro x hx
  exact (adjoint_product x).trans (hpaid _ (multiplication_paid x hx))

theorem polynomial_read_on_support
    {ι K M : Type} [Mul K] [Zero K]
    {evaluate : (ι → K) → (ι → K) → K}
    {small large : (ι → K) → Prop} {h v : ι → K}
    {model : M → ι → K}
    (hpaid : annihilates evaluate large h)
    (multiplication_paid : ∀ x, small x → large (mark v x))
    (adjoint_product : ∀ x, evaluate (mark h v) x = evaluate h (mark v x))
    (full_room : ∀ r, annihilates evaluate small r →
      ∃ m : M, ∀ i, r i = h i * model m i)
    (cancel : ∀ a b c : K, a ≠ 0 → a * b = a * c → b = c) :
    ∃ m : M, ∀ i, h i ≠ 0 → v i = model m i := by
  obtain ⟨m, hm⟩ := full_room _
    (marked_annihilator hpaid multiplication_paid adjoint_product)
  refine ⟨m, ?_⟩
  intro i hi
  exact cancel _ _ _ hi (hm i)

end RKResearch.PaidHeadMultiplier
