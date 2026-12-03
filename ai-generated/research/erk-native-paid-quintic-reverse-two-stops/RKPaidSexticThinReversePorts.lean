module

public import RKPaidBandKernelLine
public import RKPaidReverseEarnedTwoPorts

import Lean.Elab.Tactic.Omega

@[expose] public section

/-! Original fifth-degree fit: after the genuine rank-two grade
7-to-8 step, retain two unmasked and one masked reverse read. -/

namespace RKResearch.Certified.Graded.Reverse.Thin

open RKResearch Polynomial Module RKCert.Endpoint RKCert.Endpoint.WeightedClock
open scoped Classical Matrix

noncomputable section

variable {K : Type*} [Field K] {s : ℕ}
variable {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b f : Fin (s+1) → K}

/-- Complete actual reverse port adapter. The original full quadratic
annihilator and the numerical rank-two step are explicit premises.
The physically latest contrast and latest different-clock contrast
need not be consecutive. -/
theorem original_sixteen_quintic_paid_reverse_ports
    (ha : ∀ i j, i ≤ j → A i j=0) (ho : HasOrder 16 A b)
    (rank : finrank K (treeSpace A 8)=finrank K (treeSpace A 7)+2)
    (band : annih (treeSpace A 8)=
      weightedBand (reflectedClock A) (quadraticSeed A b) 6)
    (sites : 8 ≤ (weightedSites (reflectedClock A) (quadraticSeed A b)).card)
    (live : b (Fin.last s)≠0) (unit : nodes A (Fin.last s)=1)
    (atZero : quadraticSeed A b (Fin.last s)=0)
    (Q P : K[X]) (qn : Q≠0) (qd : Q.natDegree≤5) (pd : P.natDegree≤4)
    (qfit : ∀ i, quadraticSeed A b i*f i=Q.eval (reflectedClock A i)*quadraticSeed A b i)
    (pfit : ∀ i, reflectedClock A i*b i*f i=P.eval (reflectedClock A i)*quadraticSeed A b i) :
    Nonempty (PaidEarnedTwoPorts A b Q P 1 0) := by
  have cover := actual_band_terminal_zero_row (m:=7) (k:=6) ha ho (by decide) (by decide)
    rank band (by omega) live unit atZero
  have y0 : reflectedClock A (Fin.last s)=0 := by simp [reflectedClock,unit]
  have col (i : Fin (s+1)) : A i (Fin.last s)=0 := ha i _ (Fin.le_last i)
  exact paid_reverse_earn_two_ports (m:=7) ha ho y0 col cover Q P qn 1 0
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) qfit pfit

end
end RKResearch.Certified.Graded.Reverse.Thin
