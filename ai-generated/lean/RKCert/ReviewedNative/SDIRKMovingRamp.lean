module

public import RKCert.ReviewedNative.SDIRKMovingLoanLift
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # Exact-width views of the first seven real moving lifts -/

namespace RKResearch.Certified.SDIRKReusableCohorts

/-- The first seven lifts are the same actual moving construction,
specialized to its early range without virtual copies. The exact
width here is the reflecting rule's p+1 actual sites. -/
theorem MovingState.exists_paidRampSucc {K : Type*} [Field K] [Fintype K]
    {P m old : ℕ} (S : MovingState K P m old) (ramp : m<106)
    (scope : 2*(m+1)+1≤P) (wide : 5*P<Fintype.card K) (paid : (P.factorial : K) ≠ 0) :
    Nonempty (MovingState K P (m+1) (old+(2*(m+1)+2))) := by
  obtain ⟨T⟩ := S.exists_paidMovingSucc scope wide paid
  rw [← movingIncrement_early S.first (by omega)]
  exact ⟨T.after⟩

/-- Exact widths on the no-copy ramp. A step appends all p+1 sites
of its degree-p reflecting rule and removes no virtual rows. -/
def movingRampWidth : ℕ → ℕ
  | 0 => 10001
  | j+1 => movingRampWidth j + (2*((99+j)+1)+2)

/-- The fully placed initial state and all seven real depth-increase
steps, with the ordinary rooted-tree order predicate at every width. -/
theorem exists_paidMovingRamp {K : Type*} [Field K] [Fintype K]
    (P j : ℕ) (ramp : j≤7) (scope : 2*(99+j)+1≤P) (wide : 5*P<Fintype.card K)
    (paid : (P.factorial : K) ≠ 0) :
    Nonempty (MovingState K P (99+j) (movingRampWidth j)) := by
  induction j with
  | zero => exact exists_paidMovingState99 P scope wide paid
  | succ j ih =>
    obtain ⟨S⟩ := ih (by omega) (by omega)
    exact S.exists_paidRampSucc (by omega) scope wide paid

/-- The ramp has reached the usual square-root depth and is ready
for the steady lifts, at actual width 11,457 and ordinary order at
least 213. It uses no assumption about an older tableau or clocks. -/
theorem exists_paidMovingState106 {K : Type*} [Field K] [Fintype K]
    (P : ℕ) (scope : 213≤P) (wide : 5*P<Fintype.card K) (paid : (P.factorial : K) ≠ 0) :
    Nonempty (MovingState K P 106 11457) :=
  exists_paidMovingRamp P 7 (by decide) scope wide paid

end RKResearch.Certified.SDIRKReusableCohorts
