module

public import RKCert.ReviewedNative.NativeQuadraticClassSelector
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # Count all physical pairs on a quadratic mesh, including common roots

This is the upper-bound direction before the pair count is known. A clock
occurring twice contributes a double factor; this remains true for Q=0. -/
namespace RKResearch.Certified.Graded.NativeQuadraticClassSelector

open Polynomial
noncomputable section
variable {K : Type*} [Field K] [DecidableEq K]
variable {G Q R P : K[X]}

/-- Distinct physical pairs are counted with their clock multiplicities. -/
theorem pair_count_le_eliminant_degree (S : Finset (K×K))
    (mesh : ∀ p∈S, G.eval p.1=Q.eval p.1*p.2)
    (square : ∀ p∈S, p.2^2=R.eval p.1*p.2+P.eval p.1)
    (nz : eliminant G Q R P ≠ 0) : S.card ≤ (eliminant G Q R P).natDegree := by
  have cover := eliminant_roots_cover S mesh square nz
  have bound := (Multiset.card_le_card cover).trans (card_roots' _)
  simpa only [Multiset.card_map,Finset.card_val] using bound

theorem leading_pair_count_le_fourteen (S : Finset (K×K))
    (mesh : ∀ p∈S, G.eval p.1=Q.eval p.1*p.2)
    (square : ∀ p∈S, p.2^2=R.eval p.1*p.2+P.eval p.1)
    (gd : G.natDegree=7) (qd : Q.natDegree≤3) (rd : R.natDegree≤4) (pd : P.natDegree≤6)
    (top : (G-R*Q).coeff 7≠0) : S.card ≤ 14 := by
  have deg := eliminant_degree_fourteen gd qd rd pd top
  have nz : eliminant G Q R P ≠ 0 := by
    intro z
    rw [z,natDegree_zero] at deg
    omega
  exact (pair_count_le_eliminant_degree S mesh square nz).trans deg.le

end
end RKResearch.Certified.Graded.NativeQuadraticClassSelector
