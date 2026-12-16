module

import RKCert.ReviewedNative.SDIRKMarkedCohorts
import Lean.Elab.Tactic.Omega

open RKResearch FiniteRootedTree RKResearch.Certified.SDIRKReusableCohorts
  RKResearch.Certified.TwoDonorDense RKResearch.Certified.ParametricNodalMoments
open scoped Matrix

/-- The same genuine previous cohort pays the base bank and the deepest
bank at a steady step. The newest cohort is not an extra decoder premise. -/
private theorem steady_from_previous_cohort {σ ι K : Type*}
    [DecidableEq σ] [Fintype ι] [DecidableEq ι] [Field K]
    {A : Matrix ι ι K} {b : ι → K} {x : σ → K} {n L : ℕ}
    (C : StageCohort A x (n+L+1)) (range : L+1<n)
    (old : HasOrder (2*n-1) A b) (paid : ((2*n-1).factorial : K) ≠ 0)
    (base deep : Finset σ) (baseCount : base.card=2) (deepCount : deep.card=2*(L+1))
    (baseDistinct : Set.InjOn x (base : Set σ)) (deepDistinct : Set.InjOn x (deep : Set σ))
    (baseGate : MvPolynomial.eval x (sampleGramGate base (n-1-1)) ≠ 0)
    (deepGate : MvPolynomial.eval x (sampleGramGate deep (n-(L+1)-1)) ≠ 0) :
    ∃ (D : Matrix (Fin (n+1)) ι K) (E : Matrix (Fin (n+L+1)) ι K),
      IsDecoder A n D ∧ IsDecoder A (n+L) E := by
  have baseBank := C.exists_paidBorrowedDecoder (k:=1) (by omega) (by omega)
    old paid base baseCount baseDistinct baseGate
  have deepBank := C.exists_paidBorrowedDecoder (k:=L+1) range (by omega)
    old paid deep deepCount deepDistinct deepGate
  have baseIndex : n+1-1 = n := by omega
  have deepIndex : n+(L+1)-1 = n+L := by omega
  rw [baseIndex] at baseBank
  rw [deepIndex] at deepBank
  obtain ⟨D,decD⟩ := baseBank
  obtain ⟨E,decE⟩ := deepBank
  exact ⟨D,E,decD,decE⟩

#check @StageCohort.append
#check @StageCohort.of_paidDecodedAppend
#check @paid_movingCohort_gate_ne_zero
#check @StageCohort.exists_paidBorrowedDecoder
#check @StageCohort.exists_paidPreparedDecoder
#check @StageCohort.exists_paidJumpPreparation
#check @steady_from_previous_cohort

#print axioms StageCohort.append
#print axioms StageCohort.of_paidDecodedAppend
#print axioms paid_movingCohort_gate_ne_zero
#print axioms StageCohort.exists_paidBorrowedDecoder
#print axioms StageCohort.exists_paidPreparedDecoder
#print axioms StageCohort.exists_paidJumpPreparation
#print axioms steady_from_previous_cohort
