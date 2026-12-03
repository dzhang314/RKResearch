module

public import RKPaidReverseContrastSupply
public import RKPaidReversePhysicalChronology

import Lean.Elab.Tactic.Omega

@[expose] public section

/-! The actual two fitting identities and the paid cover earn two
noncoincident original ports, now without a separate clock supply guard. -/
namespace RKResearch.Certified.Graded.Reverse.Thin

open RKResearch Polynomial Module RKCert.Endpoint
open scoped Matrix

noncomputable section

variable {K : Type*} [Field K] {s p m : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b f : Fin s→K}

/-- Both physical stops and all their primitive reads, with their
original strict suffix data retained for subsequent cancellations. -/
structure PaidEarnedTwoPorts (A : Matrix (Fin s) (Fin s) K) (b : Fin s→K)
    (Q P : K[X]) (d₀ d₁ : ℕ) where
  stops : PaidReverseTwoStopData A b Q P
  firstNonzero : reflectedClock A stops.first≠0
  secondNonzero : reflectedClock A stops.second≠0
  firstRead : ∀ R : K[X], R.natDegree≤d₀ →
    (primitive (R*(X*Q))).eval (reflectedClock A stops.first)=0
  secondRead : ∀ R : K[X], R.natDegree≤d₁ →
    (primitive ((R*(X-C (reflectedClock A stops.first)))*(X*Q))).eval
      (reflectedClock A stops.second)=0

/-- The nonzero leading fit and exact scalar mass justify two distinct
active original contrast clocks. The unmasked/masked degree budgets
remain separate. No assertion of a cover or width is made. -/
theorem paid_reverse_earn_two_ports (ha : ∀ i j,i≤j → A i j=0) (ho : HasOrder p A b)
    {t : Fin s} (y0 : reflectedClock A t=0) (col : ∀ k,A k t=0)
    (cover : ∀ w∈annih (treeSpace A m), w t=0 →
      ∀ i, quadraticSeed A b i=0 → w i=0)
    (Q P : K[X]) (qn : Q≠0) (d₀ d₁ : ℕ)
    (mQ : 2*Q.natDegree+4≤p) (mP : Q.natDegree+P.natDegree+5≤p)
    (q₀ : m+Q.natDegree+d₀+3≤p) (p₀ : m+P.natDegree+d₀+4≤p)
    (q₁ : m+Q.natDegree+d₁+4≤p) (p₁ : m+P.natDegree+d₁+5≤p)
    (qfit : ∀ i, quadraticSeed A b i*f i=Q.eval (reflectedClock A i)*quadraticSeed A b i)
    (pfit : ∀ i, reflectedClock A i*b i*f i=P.eval (reflectedClock A i)*quadraticSeed A b i) :
    Nonempty (PaidEarnedTwoPorts A b Q P d₀ d₁) := by
  have two := paid_reverse_contrast_many ho Q P qn mQ mP
  obtain ⟨D⟩ := exists_paid_reverse_two_stop_data Q P two
  have first := paid_reverse_contrast_true_support qfit pfit D.firstActive
  have second := paid_reverse_contrast_true_support qfit pfit D.secondActive
  refine ⟨⟨D,first.2.1,second.2.1,?_,?_⟩⟩
  · intro R hR
    exact D.first_primitive_paid ha ho y0 col cover qfit pfit R (by omega) (by omega)
  · intro R hR
    exact D.second_primitive_paid ha ho y0 col cover qfit pfit R (by omega) (by omega)

end
end RKResearch.Certified.Graded.Reverse.Thin
